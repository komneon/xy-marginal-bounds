"""Finite-volume connected response in the inhomogeneous XY twist measure.

Samples a homogeneous compact XY chain and reweights to J+t*d. W is the
long-bond twist cost per unit g, V is the homogeneous long-bond energy per
unit g. At fixed t the exact g-derivative of <W> is Cov(W, V+t*W).
"""

import argparse
import json
import math
from pathlib import Path

import numpy as np

from xy_compact_pilot import configurations, lattice


def trial_field(size, radius, K):
    coordinates = np.arange(size)
    x = (coordinates - 0.25 + size / 2) % size - size / 2
    y = (coordinates + 0.25 + size / 2) % size - size / 2
    bump = np.log(radius / np.clip(np.hypot(x[:, None], y), 1, radius))
    return (bump - np.roll(bump, size // 2, axis=0)) / (2 * np.pi * K)


def bond_changes(field):
    return [2 * np.sinh((field - np.roll(field, 1, axis)) / 2) ** 2 for axis in (0, 1)]


def long_cost(spin, power, kernel, positive, negative):
    cross = np.fft.fft2(spin * positive) * np.fft.fft2(spin * negative).conj()
    return np.sum(kernel * (cross.real - power)) / (2 * spin.size)


def check_pairs():
    size, sigma, K = 8, 15 / 8, 1.2
    _, kernel, _ = lattice(size, sigma)
    spin = np.exp(2j * np.pi * np.random.default_rng(491).random((size, size)))
    field = trial_field(size, 2, K)
    power = abs(np.fft.fft2(spin)) ** 2
    measured = long_cost(spin, power, kernel, np.exp(field), np.exp(-field))
    direct = 0.0
    for dx, dy in np.ndindex(size, size):
        distance2 = min(dx, size - dx) ** 2 + min(dy, size - dy) ** 2
        if distance2 <= 1:
            continue
        change = 2 * np.sinh((field - np.roll(field, (dx, dy), (0, 1))) / 2) ** 2
        corr = (spin.conj() * np.roll(spin, (dx, dy), (0, 1))).real
        direct += np.sum(change * corr) * distance2 ** (-1 - sigma / 2) / 2
    np.testing.assert_allclose(measured, direct, rtol=1e-11, atol=4e-14)


def moments(chain, kernel, fields, ts, K, g, samples):
    size = kernel.shape[0]
    factors = [(np.exp(a), np.exp(-a), bond_changes(a)) for a in fields]
    totals = np.zeros((len(fields), len(ts), 5))
    for spin_x, spin_y in chain:
        spin = (spin_x + 1j * spin_y).reshape(size, size)
        power = abs(np.fft.fft2(spin)) ** 2
        V = np.sum(kernel * power) / (2 * spin.size)
        near_correlations = [(spin.conj() * np.roll(spin, 1, axis)).real for axis in (0, 1)]
        for index, (positive, negative, near_changes) in enumerate(factors):
            W = long_cost(spin, power, kernel, positive, negative)
            near = sum(np.sum(d * c) for d, c in zip(near_changes, near_correlations))
            weights = np.exp(ts * (K * near + g * W))
            derivative_energy = V + ts * W
            totals[index] += np.column_stack((weights, weights**2, weights * W,
                                              weights * derivative_energy,
                                              weights * W * derivative_energy))
    return totals / samples


def estimators(raw):
    w, w2, wW, wV, wWV = np.moveaxis(raw, -1, 0)
    mean = wW / w
    cov = wWV / w - mean * wV / w
    return np.stack((mean, cov, w**2 / w2), axis=-1)


def jackknife(raw):
    n = len(raw)
    full = estimators(raw.mean(axis=0))
    leave_out = np.array([estimators((raw.sum(axis=0) - row) / (n - 1)) for row in raw])
    return n * full - (n - 1) * leave_out.mean(axis=0), np.sqrt(n - 1) * leave_out.std(axis=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--sizes", type=int, nargs="+", default=[64, 128])
    parser.add_argument("--g", type=float, default=0.02)
    parser.add_argument("--K", type=float, default=1.2)
    parser.add_argument("--replicas", type=int, default=8)
    parser.add_argument("--samples", type=int, default=1600)
    parser.add_argument("--warmup", type=int, default=10000)
    parser.add_argument("--stride", type=int, default=3)
    parser.add_argument("--seed", type=int, default=618391)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not (0 < args.K < math.inf and 0 <= args.g < math.inf):
        parser.error("use finite K>0 and g>=0")
    if any(s < 32 or s % 2 for s in args.sizes):
        parser.error("use even sizes >= 32")
    if args.replicas < 3 or args.samples < 1 or args.stride < 1 or args.warmup < 0:
        parser.error("need three replicas, positive samples and stride, and nonnegative warmup")
    check_pairs()
    ts = np.array([0.0, 0.5, 1.0])
    sigma = 15 / 8
    rng = np.random.default_rng(args.seed)
    blocks = []
    for size in args.sizes:
        geometry, kernel, _ = lattice(size, sigma)
        radii = [2**j - 1 for j in range(2, size.bit_length()) if 8 * 2**j <= size]
        fields = [trial_field(size, r, args.K) for r in radii]
        replicas = []
        for index in range(args.replicas):
            seed = int(rng.integers(0, 2**32))
            ordered = index % 2 == 0
            chain = configurations(size, args.K, args.g, *geometry, seed, ordered, args.warmup,
                                   args.samples, args.stride, False)
            raw = moments(chain, kernel, fields, ts, args.K, args.g, args.samples)
            replicas.append(dict(seed=seed, ordered=ordered, moments=raw.tolist()))
        estimate, se = jackknife(np.array([r["moments"] for r in replicas]))
        blocks.append(dict(size=size, radii=radii, replicas=replicas))
        print("L R t  <W>  SE  Cov(W,V+tW)  SE  weight_fraction", flush=True)
        for j, radius in enumerate(radii):
            for k, t in enumerate(ts):
                w, cov, fraction = estimate[j, k]
                print(f"{size} {radius} {t:g}  {w:.5f} {se[j,k,0]:.5f}  "
                      f"{cov:.5f} {se[j,k,1]:.5f}  {fraction:.5f}", flush=True)
    if args.output:
        settings = {k: v for k, v in vars(args).items() if k != "output"}
        settings.update(sigma=sigma, interpolation=ts.tolist(), shift=[0.25, -0.25],
                        moments=["weight", "weight_sq", "weight_W", "weight_dHdg", "weight_W_dHdg"])
        args.output.write_text(json.dumps(dict(settings=settings, blocks=blocks), indent=2)
                               + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
