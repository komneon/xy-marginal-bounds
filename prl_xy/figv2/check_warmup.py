"""Compare two disjoint measurement windows of the same L=64, K=2 chains.

Run without arguments to read the saved chain means. Use --regenerate to
reproduce the later window with the original seeds and initial conditions.
The later measurements are a diagnostic and do not enter Figure 2.
"""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from math import hypot, isfinite, sqrt
from pathlib import Path
from statistics import mean, stdev


DATA = Path(__file__).resolve().parent / "data"
ORIGINAL = DATA / "L64_replicas.csv"
LATER = DATA / "L64_K2_warmup.csv"
WARMUP, SAMPLES, STRIDE = 32000, 1536, 4
REPLICAS = range(12)
RADII = range(1, 16)
OBSERVABLES = ("C_axis", "D_shell")


def read_table(path, couplings):
    """Index measurements by coupling, radius and observable, then by chain."""
    seeds, values = {}, {}
    with path.open(encoding="utf-8", newline="") as handle:
        for row in csv.DictReader(handle):
            k, r = float(row["K"]), int(row["radius"])
            rep, seed = int(row["replica"]), int(row["seed"])
            initial = "aligned" if rep % 2 == 0 else "random"
            if (int(row["L"]) != 64 or float(row["g"]) != .01 or k not in couplings
                    or r not in RADII or rep not in REPLICAS or row["initial"] != initial
                    or seeds.setdefault((k, rep), seed) != seed):
                raise ValueError(f"Inconsistent chain metadata in {path.name}")
            if path == LATER:
                settings = tuple(int(row[x]) for x in ("warmup_clusters", "samples", "cluster_stride"))
                if settings != (WARMUP, SAMPLES, STRIDE):
                    raise ValueError(f"Unexpected sampling settings in {path.name}")
            for obs in OBSERVABLES:
                group = values.setdefault((k, r, obs), {})
                x = float(row[obs])
                if rep in group or not isfinite(x):
                    raise ValueError(f"Duplicate or invalid measurement in {path.name}")
                group[rep] = x
    if (len(values) != len(couplings) * len(RADII) * len(OBSERVABLES)
            or any(len(group) != len(REPLICAS) for group in values.values())
            or len(set(seeds.values())) != len(couplings) * len(REPLICAS)):
        raise ValueError(f"Incomplete data or reused seeds in {path.name}")
    return seeds, values


def regenerate(seeds):
    from gen_extra_data import run_l64_chain

    jobs = [(64, 2., .01, rep, seeds[2., rep], WARMUP, SAMPLES, STRIDE) for rep in REPLICAS]
    with ProcessPoolExecutor(max_workers=4) as pool:
        blocks = list(pool.map(run_l64_chain, jobs))
    with LATER.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.writer(handle, lineterminator="\n")
        writer.writerow(("L", "K", "g", "replica", "seed", "initial", "warmup_clusters",
                         "samples", "cluster_stride", "radius", *OBSERVABLES))
        for block in blocks:
            for row in block:
                writer.writerow((*row[:6], WARMUP, SAMPLES, STRIDE, *row[6:]))
    print(f"Saved {LATER}")


def se(xs):
    return stdev(xs) / sqrt(len(xs))


def split(group):
    """Mean and standard error for the aligned minus random contrast."""
    aligned = [group[i] for i in REPLICAS if i % 2 == 0]
    random = [group[i] for i in REPLICAS if i % 2 == 1]
    a, b = mean(aligned), mean(random)
    return a, b, a - b, hypot(se(aligned), se(random))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true", help="Rerun all 12 chains for the later window")
    args = parser.parse_args()
    seeds, original = read_table(ORIGINAL, (1., 1.2, 1.5, 2.))
    if args.regenerate:
        regenerate(seeds)
    new_seeds, later = read_table(LATER, (2.,))
    if any(new_seeds[key] != seeds[key] for key in new_seeds):
        raise ValueError("The two windows have different seeds")

    contrasts = {}
    for key, group in original.items():
        _, _, diff, error = split(group)
        contrasts[key] = abs(diff) / error
    peak = max(contrasts, key=contrasts.get)
    k, radius, obs = peak
    print(f"L=64 original window, maximum |aligned - random| / SE over {len(contrasts)} comparisons"
          f" = {contrasts[peak]:.6f} at K={k:g}, {obs}({radius})")

    key = (2., 7, "D_shell")
    print("K=2, D(7) group difference = aligned minus random")
    print("Warmup      aligned     random      difference  SE(diff)    diff/SE     mean        SE(mean)")
    for warmup, group in ((16000, original[key]), (WARMUP, later[key])):
        a, b, diff, error = split(group)
        result = (a, b, diff, error, diff / error, mean(group.values()), se(group.values()))
        print(f"{warmup:5d}      " + "  ".join(f"{x:10.7f}" for x in result))
    changes = [later[key][i] - original[key][i] for i in REPLICAS]
    print(f"Paired D(7) change (later minus original) = {mean(changes):.7f}, SE = {se(changes):.7f}")


if __name__ == "__main__":
    main()
