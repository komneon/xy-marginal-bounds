"""Measure the second spatial moment of thermally weighted long bonds.

For R <= |z| < 2R on a periodic square lattice, B_R is the sum of
|z|**(-sigma) C(z) over directed displacements. Dividing by the same sum
with C=1 gives the weighted shell correlation. The dimensionless quantity
D_R = R**(2-sigma) times that correlation removes the exact lattice shell
weight. All annuli stop before the minimum-image radius L/2.
"""

import argparse
import json
import math
from pathlib import Path

import numpy as np

from xy_compact_pilot import configurations, lattice


def shell_geometry(size, sigma):
    coord = np.arange(size)
    coord = np.minimum(coord, size - coord)
    distance2 = coord[:, None] ** 2 + coord[None, :] ** 2
    shells = []
    radius = 2
    while 4 * radius <= size:
        mask = (distance2 >= radius**2) & (distance2 < (2 * radius) ** 2)
        shells.append((radius, mask, distance2[mask].astype(float) ** (-sigma / 2)))
        radius *= 2
    return shells


def shell_moments(corr, shells):
    return np.array([weights @ corr[mask] for _, mask, weights in shells])


def check_fourier_normalization():
    size = 8
    angle = np.random.default_rng(721).uniform(-np.pi, np.pi, (size, size))
    spin = np.exp(1j * angle)
    fft_corr = np.fft.ifft2(abs(np.fft.fft2(spin)) ** 2).real / spin.size
    direct = np.array([[np.mean((spin.conj() * np.roll(spin, (x, y), (0, 1))).real)
                        for y in range(size)] for x in range(size)])
    np.testing.assert_allclose(fft_corr, direct, atol=3e-15, rtol=0)
    np.testing.assert_allclose(fft_corr[0, 0], 1, atol=3e-15, rtol=0)


def measure_replica(size, K, g, geometry, shells, seed, ordered, warmup, samples, stride):
    power = np.zeros((size, size))
    chain = configurations(size, K, g, *geometry, seed, ordered, warmup, samples, stride, False)
    for sx, sy in chain:
        spin = (sx + 1j * sy).reshape(size, size)
        power += abs(np.fft.fft2(spin)) ** 2
    corr = np.fft.ifft2(power).real / (samples * size**2)
    np.testing.assert_allclose(corr[0, 0], 1, atol=2e-10, rtol=0)
    return shell_moments(corr, shells)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--sizes", nargs="+", type=int, default=[64, 128])
    parser.add_argument("--g", nargs="+", type=float, default=[0, 0.02])
    parser.add_argument("--K", type=float, default=1.2)
    parser.add_argument("--sigma", type=float, default=15 / 8)
    parser.add_argument("--replicas", type=int, default=8)
    parser.add_argument("--warmup", type=int, default=10000)
    parser.add_argument("--samples", type=int, default=3000)
    parser.add_argument("--stride", type=int, default=3)
    parser.add_argument("--seed", type=int, default=357911)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if any(s < 8 or s % 2 for s in args.sizes) or not (0 < args.sigma < 2):
        parser.error("use even side lengths >= 8 and 0 < sigma < 2")
    if not all(math.isfinite(v) and v >= 0 for v in [args.K, *args.g]):
        parser.error("use finite nonnegative couplings")
    if args.replicas < 2 or min(args.samples, args.stride) < 1 or args.warmup < 0:
        parser.error("need two replicas, positive samples and stride, and nonnegative warmup")

    check_fourier_normalization()
    rng = np.random.default_rng(args.seed)
    blocks = []
    for size in args.sizes:
        geometry, _, _ = lattice(size, args.sigma)
        shells = shell_geometry(size, args.sigma)
        radii = np.array([r for r, _, _ in shells])
        weight = np.array([w.sum() for _, _, w in shells])
        for g in args.g:
            replicas = []
            for index in range(args.replicas):
                seed = int(rng.integers(0, 2**32))
                ordered = index % 2 == 0
                values = measure_replica(size, args.K, g, geometry, shells, seed, ordered,
                                         args.warmup, args.samples, args.stride)
                replicas.append(dict(seed=seed, ordered=ordered, B=values.tolist()))
            blocks.append(dict(size=size, g=g, radii=radii.tolist(),
                               shell_weight=weight.tolist(), replicas=replicas))
            d = np.array([v["B"] for v in replicas]) * radii**(2 - args.sigma) / weight
            print(f"L={size}  g={g:g}   R       D_R       SE    D_2R - D_R        SE", flush=True)
            for j, radius in enumerate(radii):
                error = np.std(d[:, j], ddof=1) / math.sqrt(args.replicas)
                row = f"{radius:22d}  {d[:, j].mean():.7f}  {error:.7f}"
                if j + 1 < len(radii):
                    inc = d[:, j + 1] - d[:, j]
                    row += f"   {inc.mean(): .7f}   {inc.std(ddof=1)/math.sqrt(args.replicas):.7f}"
                print(row, flush=True)
    if args.output:
        settings = {key: value for key, value in vars(args).items() if key != "output"}
        args.output.write_text(json.dumps(dict(settings=settings, blocks=blocks), indent=2)
                               + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
