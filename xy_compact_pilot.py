"""Sample a compact square-lattice XY model with nearest-neighbor coupling K
and a ferromagnetic tail g/r**(2+sigma) for minimum-image distances r > 1.
K and g both include inverse temperature. Periodic boundaries, lattice unit one.

Use Python with NumPy and Numba: python xy_compact_pilot.py
Independent replicas alternate between ordered and random initial states.
Measurements are separated by a fixed number of Wolff cluster flips.
eta_eff compares correlations at half the box length on sizes L and L/2.
The covariance with the long-range interaction gives d(log C)/dg. The JSON
stores each replica's sufficient statistics, including the two intensities
used for the second-moment correlation length. Pass --output FILE to save it.
"""

import argparse
import json
import math
from pathlib import Path

import numpy as np
from numba import njit


def lattice(size, sigma):
    sites = np.arange(size * size).reshape(size, size)
    neighbors = np.column_stack([np.roll(sites, step, axis).ravel()
                                 for axis in (0, 1) for step in (-1, 1)])
    indices = np.arange(size)
    squared = np.minimum(indices, size - indices) ** 2
    radius_sq = squared[:, None] + squared[None, :]
    offsets = np.argwhere(radius_sq > 1)
    weights = radius_sq[radius_sq > 1] ** (-1 - sigma / 2)
    cumulative = weights.cumsum()
    kernel = np.zeros_like(radius_sq, dtype=float)
    kernel[radius_sq > 1] = weights
    parity = 1 - 2 * (indices % 2)
    half_phase = (parity[:, None] + parity[None, :]) / 2
    return (neighbors, offsets, cumulative / cumulative[-1], cumulative[-1]), np.fft.fft2(kernel).real, half_phase


@njit
def configurations(size, K, g, neighbors, offsets, cdf, tail_sum,
                   seed, ordered, warmup, samples, stride, direct_bonds):
    np.random.seed(seed)
    count = size * size
    angles = np.zeros(count) if ordered else np.random.uniform(0, 2 * np.pi, count)
    spin_x, spin_y = np.cos(angles), np.sin(angles)
    marked = np.zeros(count, dtype=np.int64)
    cluster = np.empty(count, dtype=np.int64)
    proposal_rate = 2 * g * tail_sum
    weights = np.diff(np.concatenate((np.zeros(1), cdf))) * tail_sum

    for tick in range(1, warmup + samples * stride + 1):
        angle = np.random.uniform(0, 2 * np.pi)
        nx, ny = np.cos(angle), np.sin(angle)
        first = np.random.randint(count)
        cluster[0] = first
        marked[first] = tick
        head, tail = 0, 1
        while head < tail:
            site = cluster[head]
            head += 1
            projected = nx * spin_x[site] + ny * spin_y[site]
            for j in neighbors[site]:
                if marked[j] == tick:
                    continue
                product = projected * (nx * spin_x[j] + ny * spin_y[j])
                if product > 0 and np.random.random() < -np.expm1(-2 * K * product):
                    marked[j] = tick
                    cluster[tail] = j
                    tail += 1
            if g == 0:
                continue
            # A Poisson proposal process per displacement thinned by the positive
            # projection product gives the Wolff probability 1-exp(-2*g*w*p).
            # Direct Bernoulli sampling is available for small-lattice checks.
            proposals = len(offsets) if direct_bonds else np.random.poisson(proposal_rate)
            for draw in range(proposals):
                offset = draw if direct_bonds else np.searchsorted(cdf, np.random.random(), side="right")
                x = (site // size + offsets[offset, 0]) % size
                y = (site % size + offsets[offset, 1]) % size
                j = x * size + y
                if marked[j] == tick:
                    continue
                product = projected * (nx * spin_x[j] + ny * spin_y[j])
                if product <= 0:
                    continue
                chance = -np.expm1(-2 * g * weights[offset] * product) if direct_bonds else product
                if np.random.random() < chance:
                    marked[j] = tick
                    cluster[tail] = j
                    tail += 1

        for site in cluster[:tail]:
            shift = 2 * (nx * spin_x[site] + ny * spin_y[site])
            spin_x[site] -= nx * shift
            spin_y[site] -= ny * shift

        if tick > warmup and (tick - warmup) % stride == 0:
            yield spin_x, spin_y


def measure(chain, kernel_spectrum, half_phase):
    """C at half the box, m^2, lowest-momentum intensity, V and C*V.

    V is the extensive positive cosine sum multiplying -g in the action.
    The sum of |FFT(exp(i*theta))|^2 over momenta is N^2 for N unit spins.
    """
    total = np.zeros(5)
    count = half_phase.size
    for n, (spin_x, spin_y) in enumerate(chain, start=1):
        spin = (spin_x + 1j * spin_y).reshape(half_phase.shape)
        power = np.abs(np.fft.fft2(spin)) ** 2
        corr = np.sum(half_phase * power) / count**2
        m2 = power[0, 0] / count**2
        mq2 = (power[1, 0] + power[-1, 0] + power[0, 1] + power[0, -1]) / (4 * count**2)
        potential = np.sum(kernel_spectrum * power) / (2 * count)
        total += (corr, m2, mq2, potential, corr * potential)
    return total / n


def log_response(replica_means):
    # Products of means from different replicas estimate <C><V> without
    # autocorrelation bias inside an individual chain.
    corr, _, _, potential, cross = replica_means.T
    n = len(corr)
    disconnected = (corr.sum() * potential.sum() - corr @ potential) / (n * (n - 1))
    return (cross.mean() - disconnected) / corr.mean()


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--sizes", type=int, nargs="+", default=[16, 32, 64])
    parser.add_argument("--K", type=float, default=1.2)
    parser.add_argument("--g", type=float, nargs="+", default=[0, 0.02, 0.06])
    parser.add_argument("--sigma", type=float, default=15 / 8)
    parser.add_argument("--replicas", type=int, default=8)
    parser.add_argument("--warmup", type=int, default=1200)
    parser.add_argument("--samples", type=int, default=2000)
    parser.add_argument("--stride", type=int, default=3)
    parser.add_argument("--seed", type=int, default=4189)
    parser.add_argument("--direct-bonds", action="store_true", help="slow exact all-pairs check")
    parser.add_argument("--output", type=Path, help="optional JSON with every replica mean and seed")
    args = parser.parse_args()
    if any(L < 4 or L % 2 for L in args.sizes):
        parser.error("use even sizes >= 4")
    if args.K < 0 or any(g < 0 for g in args.g) or args.sigma <= 0:
        parser.error("use ferromagnetic couplings and positive sigma")
    if args.replicas < 3 or min(args.stride, args.samples) < 1 or args.warmup < 0:
        parser.error("jackknife errors need at least three replicas; use positive samples and stride")
    seeds = np.random.default_rng(args.seed)
    records = []
    print("g       L     C(L/2)      SE(C)       eta_eff(L)   SE(eta)    dlogC/dg   SE(resp)", flush=True)
    for g in args.g:
        by_size = {}
        for size in sorted(set(args.sizes)):
            geometry, kernel_spectrum, half_phase = lattice(size, args.sigma)
            measurements = []
            for idx in range(args.replicas):
                seed = int(seeds.integers(0, 2**32))
                ordered = idx % 2 == 0
                chain = configurations(size, args.K, g, *geometry, seed, ordered,
                                       args.warmup, args.samples, args.stride, args.direct_bonds)
                row = measure(chain, kernel_spectrum, half_phase)
                records.append(dict(g=g, L=size, seed=seed, ordered=ordered, C_half=row[0],
                                    m2=row[1], mq2=row[2], V=row[3], C_half_V=row[4]))
                measurements.append(row)
            values = np.asarray(measurements)
            corr = values[:, 0].mean()
            error = values[:, 0].std(ddof=1) / np.sqrt(args.replicas)
            response = log_response(values)
            omitted = [log_response(np.delete(values, i, axis=0)) for i in range(args.replicas)]
            response_error = np.std(omitted) * np.sqrt(args.replicas - 1)
            by_size[size] = (corr, error)
            exponent = "-            -       "
            if size // 2 in by_size:
                small, small_error = by_size[size // 2]
                if min(corr, small) > 0:
                    eta = -math.log(corr / small) / math.log(2)
                    eta_error = math.hypot(error / corr, small_error / small) / math.log(2)
                    exponent = f"{eta:<12.6f} {eta_error:.6f}"
            print(f"{g:<7g} {size:<5} {corr:<11.7f} {error:<11.7f} {exponent:<21} "
                  f"{response:<10.5f} {response_error:.5f}", flush=True)
    if args.output:
        settings = {k: v for k, v in vars(args).items() if k != "output"}
        args.output.write_text(json.dumps(dict(settings=settings, replicas=records), indent=2) + "\n",
                               encoding="utf-8")


if __name__ == "__main__":
    main()
