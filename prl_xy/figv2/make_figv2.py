"""Recompute the finite-torus estimates and regenerate the three figures."""
from pathlib import Path
import sys

import numpy as np
import pandas as pd
from scipy.stats import t as student_t

PRL_XY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PRL_XY))

from figv2.make_proposal import SERIES, render_figures
from marginal_observables import gaussian_correlation, observables

DATA_DIR = Path(__file__).resolve().parent / "data"
ORIG_FIG_DIR = PRL_XY / "figures"


def load_summary(L):
    """Average within chains first. Gaussian denominators have no sampling error."""
    path = DATA_DIR / "L64_replicas.csv" if L == 64 else ORIG_FIG_DIR / "marginal_replicas.csv"
    df = pd.read_csv(path)
    radii = np.arange(1, (L-1)//4 + 1)
    if not (df.L.eq(L).all() and df.g.eq(.01).all() and set(df.K) == set(SERIES)):
        raise ValueError(f"Unexpected model in {path.name}")
    if L == 128:
        if (set(df.half) != {0, 1} or df.duplicated(["K", "replica", "radius", "half"]).any()
                or not df.groupby(["K", "replica", "radius"]).size().eq(2).all()):
            raise ValueError("Expected two distinct time blocks per chain and radius")
    elif df.duplicated(["K", "replica", "radius"]).any():
        raise ValueError("Duplicated L=64 measurements")
    chains = df[["K", "replica", "seed", "initial"]].drop_duplicates()
    if (len(chains) != 48 or chains.seed.nunique() != 48 or
            set(chains.initial) != {"aligned", "random"} or
            not chains.groupby(["K", "initial"]).size().eq(6).all()):
        raise ValueError("Unexpected chain metadata")
    means = df.groupby(["K", "radius", "replica"])[["C_axis", "D_shell"]].mean()
    _, dh = observables(np.ones((L, L)), radii)
    rows = []
    for K in SERIES:
        cg, _ = observables(gaussian_correlation(L, K, .01), radii)
        c0, _ = observables(gaussian_correlation(L, K, 0), radii)
        for i, r in enumerate(radii):
            group = means.loc[(K, r)]
            if len(group) != 12 or not np.isfinite(group.to_numpy()).all():
                raise ValueError(f"Missing chain for L={L}, K={K}, r={r}")
            c, d = group.mean()
            ec, ed = student_t.ppf(.975, 11) * group.sem()
            rows.append(dict(L=L, K=K, g=.01, radius=r, replicas=len(group),
                             C=c, C_lo=c-ec, C_hi=c+ec, C_harmonic=cg[i], C_harmonic_nn=c0[i],
                             D=d, D_lo=d-ed, D_hi=d+ed, D_harmonic=dh[i],
                             ratio=c/cg[i], ratio_lo=(c-ec)/cg[i], ratio_hi=(c+ec)/cg[i]))
    return pd.DataFrame(rows)


def main():
    summary = pd.concat([load_summary(64), load_summary(128)], ignore_index=True)
    # The exact harmonic shell sum also normalizes both interval endpoints.
    for name in ("", "_lo", "_hi"):
        summary["D_ratio" + name] = summary["D" + name] / summary.D_harmonic
    summary.to_csv(DATA_DIR / "torus_summary.csv", index=False, float_format="%.12g",
                   lineterminator="\n")
    render_figures(summary)


if __name__ == "__main__":
    main()
