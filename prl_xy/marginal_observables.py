"""Finite-torus measurements at sigma=2 for the marginal XY figures.

Generate independent hot/cold Wolff chains with the project's full minimum-image
tail. Store two time blocks per replica and separation so equilibration, errors
and figures can be recomputed without rerunning the chains.
"""
import argparse
import csv
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np


def torus(side):
    grid = np.arange(side)
    d = np.minimum(grid, side-grid)
    return d[:, None]**2 + d[None, :]**2, np.maximum(d[:, None], d[None, :])


def gaussian_correlation(side, K, g):
    """Exact correlation of exp(i theta) after removing the Gaussian zero mode."""
    h2, _ = torus(side)
    kernel = np.zeros((side, side))
    kernel[h2 == 1] = K
    kernel[h2 > 1] = g / h2[h2 > 1].astype(float)**2
    eigen = kernel.sum() - np.fft.fft2(kernel).real
    nonzero = np.ones_like(eigen, dtype=bool)
    nonzero[0, 0] = False
    if np.any(eigen[nonzero] <= 0):
        raise ValueError("The Gaussian reference must be connected.")
    inv = np.zeros_like(eigen)
    inv[nonzero] = 1/eigen[nonzero]
    green = np.fft.ifft2(inv).real
    return np.exp(green - green[0, 0])


def observables(correlation, radii):
    """Axial C and shell curvature averaged over the two lattice axes."""
    h2, hmax = torus(len(correlation))
    axial = (correlation[0, radii]+correlation[radii, 0])/2
    mass = np.zeros_like(correlation)
    np.divide(correlation, h2, out=mass, where=h2 > 1)
    perimeter = np.bincount(hmax.ravel(), weights=mass.ravel())
    cumulative = np.cumsum(perimeter)
    shell = (cumulative[2*radii]-cumulative[radii])/(4*np.log(2))
    return axial, shell


def run_chain(job):
    # Keep simulation dependencies out of the PDF rendering environment.
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from xy_compact_pilot import configurations, lattice

    L, K, g, replica, seed, warmup, samples, stride = job
    geometry, _, _ = lattice(L, 2.)
    chain = configurations(L, K, g, *geometry, seed, replica % 2 == 0,
                           warmup, samples, stride, False)
    totals = np.zeros((2, L, L))
    for t, (sx, sy) in enumerate(chain):
        z = (sx + 1j*sy).reshape(L, L)
        totals[2*t//samples] += np.abs(np.fft.fft2(z))**2
    radii = np.arange(1, (L-1)//4+1)
    records = []
    for block, spectrum in enumerate(totals):
        corr = np.fft.ifft2(spectrum).real / (L**2 * (samples//2))
        np.testing.assert_allclose(corr[0, 0], 1, atol=5e-11, rtol=0)
        axial, shell = observables(corr, radii)
        for r, c, d in zip(radii, axial, shell):
            records.append((L, K, g, replica, seed, "aligned" if replica % 2 == 0 else "random",
                            warmup, samples, stride, block, int(r), c, d))
    return records


def check_geometry():
    """Compare both FFT formulae against real-space calculations."""
    rng = np.random.default_rng(921)
    for L in (5, 8):
        z = np.exp(1j*rng.uniform(0, 2*np.pi, (L, L)))
        corr = np.fft.ifft2(np.abs(np.fft.fft2(z))**2).real/L**2
        direct = np.array([[(z*np.roll(z.conj(), (i, j), (0, 1))).real.mean()
                            for j in range(L)] for i in range(L)])
        np.testing.assert_allclose(corr, direct, atol=2e-14)
        K, g = 1.2, .01
        h2, _ = torus(L)
        xy = np.indices((L, L)).reshape(2, -1)
        delta = xy[:, :, None]-xy[:, None, :]
        d2 = h2[delta[0], delta[1]]
        J = np.zeros(d2.shape)
        J[d2 == 1] = K
        J[d2 > 1] = g/d2[d2 > 1].astype(float)**2
        cov = np.linalg.pinv(np.diag(J.sum(axis=1))-J, hermitian=True)
        exact = np.exp(-.5*(cov[0, 0]+np.diag(cov)-2*cov[0])).reshape(L, L)
        np.testing.assert_allclose(gaussian_correlation(L, K, g), exact, atol=2e-13)


def check_sampler():
    """Compare the actual Poisson-thinned sampler to continuous angular quadrature."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from xy_compact_pilot import configurations, lattice

    K, g = .65, .8
    def exact(points):
        grid = 2*np.pi*np.arange(points)/points
        u, v, w = np.meshgrid(grid, grid, grid, indexing="ij")
        axial = (np.cos(u)+np.cos(v)+np.cos(u-w)+np.cos(v-w))/4
        diagonal = (np.cos(w)+np.cos(u-v))/2
        weight = np.exp(4*K*axial + 2*(g/4)*diagonal)
        return np.array([np.average(s, weights=weight) for s in (axial, diagonal)])

    target = exact(31)
    np.testing.assert_allclose(exact(23), target, rtol=1e-13)
    neighbors, offsets, cdf, total = lattice(2, 2.)[0]
    # On the two-site axes the positive and negative nearest neighbours coincide.
    # Keep each distinct undirected bond once, as in the quadrature.
    replicas = []
    for i in range(8):
        chain = configurations(2, K, g, neighbors[:, ::2], offsets, cdf, total,
                               7813+i, i % 2 == 0, 600, 15000, 2, False)
        summed = np.zeros(2)
        for sx, sy in chain:
            for s in (sx, sy):
                summed[0] += (s[0]+s[3])*(s[1]+s[2])/4
                summed[1] += (s[0]*s[3]+s[1]*s[2])/2
        replicas.append(summed/15000)
    actual = np.mean(replicas, axis=0)
    se = np.std(replicas, axis=0, ddof=1)/np.sqrt(len(replicas))
    print("Four-site axial and diagonal C: quadrature", target, "replica means", actual, "SE", se)
    if np.any(abs(actual-target) > 5*se):
        raise ArithmeticError("The sampler disagrees with four-site quadrature.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sizes", nargs="+", type=int, default=[128])
    p.add_argument("--couplings", nargs="+", type=float, default=[1., 1.2, 1.5, 2.])
    p.add_argument("--g", type=float, default=.01)
    p.add_argument("--replicas", type=int, default=12)
    p.add_argument("--warmup", type=int, default=24000)
    p.add_argument("--samples", type=int, default=1536)
    p.add_argument("--stride", type=int, default=4)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--seed", type=int, default=8120126)
    p.add_argument("--check-sampler", action="store_true",
                   help="Check the compact sampler against exact angular integration and exit.")
    p.add_argument("--output", type=Path, default=Path(__file__).parent/"figures"/"marginal_replicas.csv")
    args = p.parse_args()
    if (min(args.sizes) < 5 or args.samples < 2 or args.samples % 2 or min(args.couplings) < 0
            or args.g <= 0 or args.replicas < 2 or args.warmup < 0 or args.stride < 1 or args.workers < 1):
        p.error("Use L >= 5, positive g, nonnegative K, even samples and at least two replicas.")
    check_geometry()
    if args.check_sampler:
        check_sampler()
        return
    jobs = []
    for L in args.sizes:
        for K in args.couplings:
            for replica in range(args.replicas):
                key = [args.seed, L, int(round(1e6*K)), int(round(1e6*args.g)), replica]
                seed = int(np.random.SeedSequence(key).generate_state(1)[0])
                jobs.append((L, K, args.g, replica, seed, args.warmup, args.samples, args.stride))
    rows = []
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for index, records in enumerate(pool.map(run_chain, jobs), 1):
            rows.extend(records)
            if index % args.replicas == 0:
                print(f"Completed {index}/{len(jobs)} chains, L={records[0][0]}, K={records[0][1]}", flush=True)
    # Only publish a data file after all of the requested independent chains finish.
    args.output.parent.mkdir(parents=True, exist_ok=True)
    temporary = args.output.with_suffix(".csv.tmp")
    with temporary.open("w", encoding="utf-8", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(("L", "K", "g", "replica", "seed", "initial", "warmup_clusters", "samples",
                         "cluster_stride", "half", "radius", "C_axis", "D_shell"))
        writer.writerows(rows)
    temporary.replace(args.output)


if __name__ == "__main__":
    main()
