"""Generate real equilibrated spin snapshots and L=64 finite-size check data for figv2.

All outputs are stored strictly inside prl_xy/figv2/data/ without touching original files.
"""
import csv
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
PRL_XY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(PRL_XY))

from xy_compact_pilot import configurations, lattice
from marginal_observables import observables


def generate_snapshots(out_dir: Path):
    """Save genuine equilibrated Wolff snapshots at L=128, sigma=2, g=0.01."""
    L, g = 128, 0.01
    geometry, _, _ = lattice(L, 2.0)
    for K, seed in ((1.0, 20261201), (1.1, 20261202), (1.2, 20261203)):
        chain = configurations(L, K, g, *geometry, seed, False, 24000, 1, 1, False)
        sx, sy = next(chain)
        theta = np.arctan2(sy, sx).reshape(L, L)
        np.save(out_dir / f"snapshot_L{L}_K{K:.2f}.npy", theta)
        c0 = np.cos(theta - theta[L // 2, L // 2])
        print(f"Snapshot K={K:.2f}: mean cos(theta-theta0)={c0.mean():.3f}, "
              f"frac<0={(c0 < 0).mean():.3f}", flush=True)


def run_l64_chain(job):
    L, K, g, replica, seed, warmup, samples, stride = job
    geometry, _, _ = lattice(L, 2.0)
    chain = configurations(L, K, g, *geometry, seed, replica % 2 == 0,
                           warmup, samples, stride, False)
    totals = np.zeros((L, L))
    for sx, sy in chain:
        z = (sx + 1j * sy).reshape(L, L)
        totals += np.abs(np.fft.fft2(z)) ** 2
    corr = np.fft.ifft2(totals).real / (L ** 2 * samples)
    radii = np.arange(1, (L - 1) // 4 + 1)
    axial, shell = observables(corr, radii)
    return [(L, K, g, replica, seed, "aligned" if replica % 2 == 0 else "random",
             int(r), float(c), float(d)) for r, c, d in zip(radii, axial, shell)]


def generate_l64(out_dir: Path):
    L, g = 64, 0.01
    couplings = [1.0, 1.2, 1.5, 2.0]
    replicas = 12
    warmup, samples, stride = 16000, 1536, 4
    jobs = []
    for K in couplings:
        for rep in range(replicas):
            seed = int(np.random.SeedSequence([202612, L, int(round(1e6 * K)), rep]).generate_state(1)[0])
            jobs.append((L, K, g, rep, seed, warmup, samples, stride))
    rows = []
    with ProcessPoolExecutor(max_workers=4) as pool:
        for idx, rec in enumerate(pool.map(run_l64_chain, jobs), 1):
            rows.extend(rec)
            if idx % replicas == 0:
                print(f"L=64 completed {idx}/{len(jobs)} (K={rec[0][1]})", flush=True)
    csv_path = out_dir / "L64_replicas.csv"
    with csv_path.open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f)
        w.writerow(("L", "K", "g", "replica", "seed", "initial", "radius", "C_axis", "D_shell"))
        w.writerows(rows)
    print(f"Saved {csv_path}", flush=True)


def main():
    out_dir = Path(__file__).parent / "data"
    out_dir.mkdir(parents=True, exist_ok=True)
    generate_snapshots(out_dir)
    generate_l64(out_dir)


if __name__ == "__main__":
    main()
