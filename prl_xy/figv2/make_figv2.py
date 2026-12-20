"""Regenerate Figs. 1–3 and the Figure 2 table from archived per-chain measurements."""
import os
from math import log, pi
from pathlib import Path
import sys

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.gridspec import GridSpec
from matplotlib.lines import Line2D
from matplotlib.patches import FancyArrowPatch, Rectangle
from matplotlib.ticker import AutoMinorLocator, FixedLocator, NullFormatter
import numpy as np
import pandas as pd
from scipy.stats import t as student_t

PRL_XY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PRL_XY))

from marginal_observables import gaussian_correlation, observables

OUT_DIR = Path(__file__).resolve().parent
DATA_DIR = OUT_DIR / "data"
ORIG_FIG_DIR = PRL_XY / "figures"

# Exact original signature palette from marginal_figure.py
INK = "#202126"
GRAY = "#61636B"
LIGHT_GRAY = "#CFD2D5"
TEAL = "#00B6BD"
DARK_TEAL = "#007C81"
SOFT_TEAL = "#DDF6F5"
VIOLET = "#8348C7"
DARK_VIOLET = "#703AAE"
SOFT_VIOLET = "#EFE7FA"
BLUE = "#378AC4"
DARK_BLUE = "#226B9D"
MAGENTA = "#C000B4"
DARK_MAGENTA = "#A00096"
SOFT_MAGENTA = "#FAE6F8"

SERIES = {
    1.0: (MAGENTA, DARK_MAGENTA, "o"),
    1.2: (VIOLET, DARK_VIOLET, "s"),
    1.5: (BLUE, DARK_BLUE, "^"),
    2.0: (TEAL, DARK_TEAL, "D"),
}
DASH = (0, (4.0, 2.3))
PLOT_RADII_128 = (1, 2, 3, 4, 6, 8, 12, 16, 22, 31)
PLOT_RADII_64 = (1, 2, 3, 4, 6, 8, 12, 15)


def set_prl_style():
    mpl.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Arial", "Helvetica", "DejaVu Sans"],
        "font.size": 8.5,
        "axes.labelsize": 9.0,
        "xtick.labelsize": 8.0,
        "ytick.labelsize": 8.0,
        "text.color": INK,
        "axes.labelcolor": INK,
        "axes.edgecolor": INK,
        "xtick.color": INK,
        "ytick.color": INK,
        "axes.linewidth": 0.8,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "legend.frameon": False,
        "xtick.direction": "in",
        "ytick.direction": "in",
        "xtick.major.size": 3.5,
        "ytick.major.size": 3.5,
        "xtick.minor.size": 2.0,
        "ytick.minor.size": 2.0,
        "xtick.major.width": 0.72,
        "ytick.major.width": 0.72,
        "axes.labelpad": 3.5,
        "mathtext.fontset": "dejavusans",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "svg.fonttype": "none",
        "svg.hashsalt": "xy-marginal-bounds",
        "savefig.facecolor": "white",
    })


def panel_tag(ax, tag, x=-0.14, y=1.035):
    """Standard PRL panel label: just (a), (b), (c) with no trailing title."""
    ax.text(x, y, tag, transform=ax.transAxes, fontsize=10.5, fontweight="bold",
            ha="left", va="bottom", clip_on=False)


def save_all(fig, stem):
    # Optional final-size geometry audit for installations with the audit toolkit.
    if os.getenv("XY_FIGURE_QA"):
        from audit_panel_alignment import require_matplotlib_panel_alignment
        panels = {"fig1_mechanism": [0, 2], "fig2_torus_data": [0, 1],
                  "fig3_bootstrap_boundary": [0, 1, 2]}[stem]
        require_matplotlib_panel_alignment(
            fig, axes=[fig.axes[i] for i in panels],
            row_groups=[["a", "b"]] if len(panels) == 2 else None,
            column_groups=[["a", "b"]] if len(panels) == 3 else None,
            json_out=Path(os.environ["XY_FIGURE_QA"]) / f"{stem}-alignment.json",
            strict=True)
    formats = {"png": {"dpi": 360}, "pdf": {"metadata": {"CreationDate": None}},
               "svg": {"metadata": {"Date": None}}}
    for ext, kwargs in formats.items():
        target = OUT_DIR / f"{stem}.{ext}"
        fig.savefig(target, bbox_inches="tight", pad_inches=0.04, **kwargs)
        if ext == "svg":
            lines = target.read_text(encoding="utf-8").splitlines()
            target.write_bytes("".join(line.rstrip() + "\n" for line in lines).encode("utf-8"))
    plt.close(fig)
    print(f"Saved {stem}.png/.pdf/.svg")


def select_best_crop(theta, half=13, m=6):
    """Select an illustrative patch on L=128 with an aligned core and mixed shell."""
    L = theta.shape[0]
    grid = np.arange(-half, half + 1)
    gx, gy = np.meshgrid(grid, grid, indexing="ij")
    dinf = np.maximum(np.abs(gx), np.abs(gy))
    core = (dinf > 0) & (dinf <= 3)
    shell = (dinf > m) & (dinf <= 2 * m)

    best_score, best_center = -1e9, (L // 2, L // 2)
    for cx in range(0, L, 4):
        for cy in range(0, L, 4):
            xs = (cx + grid) % L
            ys = (cy + grid) % L
            patch = theta[np.ix_(xs, ys)]
            c = np.cos(patch - patch[half, half])
            core_mean = c[core].mean()
            shell_neg = (c[shell] < -0.25).mean()
            shell_pos = (c[shell] > 0.6).mean()
            if core_mean > 0.65 and shell_neg > 0.12 and shell_pos > 0.25:
                score = core_mean + 2.0 * min(shell_neg, 0.35) + min(shell_pos, 0.5)
                if score > best_score:
                    best_score = score
                    best_center = (cx, cy)
    cx, cy = best_center
    xs = (cx + grid) % L
    ys = (cy + grid) % L
    patch = theta[np.ix_(xs, ys)]
    return patch - patch[half, half]


def make_fig1():
    """A selected spin patch and schematic low-temperature bounds."""
    theta = np.load(DATA_DIR / "snapshot_L128_K1.00.npy")
    half, m = 13, 6
    rel = select_best_crop(theta, half=half, m=m)
    curv = np.cos(rel)
    ang_vis = rel + pi / 2.0

    cmap = LinearSegmentedColormap.from_list(
        "xy_curv",
        [
            (0.00, "#C828BD"),  # vivid magenta (-1)
            (0.28, "#9B62DA"),  # bright violet
            (0.55, "#5A9EE0"),  # crisp sky blue (around 0)
            (0.80, "#2AD0DF"),  # bright aqua-cyan
            (1.00, "#8FF5F7"),  # luminous bright cyan (+1)
        ],
    )

    fig = plt.figure(figsize=(178 / 25.4, 78 / 25.4))
    ax_a = fig.add_axes([0.072, 0.155, 0.345, 0.765])
    cax = fig.add_axes([0.432, 0.195, 0.014, 0.680])
    ax_b = fig.add_axes([0.595, 0.155, 0.388, 0.765])

    # --- Panel (a): Real MC spin patch + long-bond curvature ---
    extent = [-half - 0.5, half + 0.5, -half - 0.5, half + 0.5]
    im = ax_a.imshow(curv.T, origin="lower", extent=extent, cmap=cmap, vmin=-1, vmax=1,
                     interpolation="nearest", alpha=0.88, zorder=1)

    grid = np.arange(-half, half + 1)
    gx, gy = np.meshgrid(grid, grid, indexing="xy")
    u = np.cos(ang_vis.T)
    v = np.sin(ang_vis.T)
    ax_a.quiver(gx, gy, u, v, pivot="mid", color="#1E2028", alpha=0.58,
                scale=34, width=0.0042, headwidth=3.6, headlength=4.0, headaxislength=3.5, zorder=2)

    for w in (2 * m + 1, 4 * m + 1):
        ax_a.add_patch(Rectangle((-w / 2, -w / 2), w, w, fill=False, ec="white", lw=2.2, zorder=3))
        ax_a.add_patch(Rectangle((-w / 2, -w / 2), w, w, fill=False, ec=INK, lw=1.1, zorder=4))

    dinf = np.maximum(np.abs(gx), np.abs(gy))
    shell_mask = (dinf > m) & (dinf <= 2 * m)
    targets = []
    sectors = [
        (lambda x, y: (x > 5) & (y > 2), True),
        (lambda x, y: (x < -4) & (y > 4), False),
        (lambda x, y: (x < -5) & (y < -2), True),
        (lambda x, y: (x > 2) & (y < -6), False),
        (lambda x, y: (x > 6) & (y >= -2) & (y <= 2), True),
    ]
    for pred, want_pos in sectors:
        cand = np.argwhere(shell_mask & pred(gx, gy))
        if len(cand) == 0:
            continue
        vals = np.array([curv.T[r, c] for r, c in cand])
        idx = int(np.argmax(vals) if want_pos else np.argmin(vals))
        r, c = cand[idx]
        targets.append((int(gx[r, c]), int(gy[r, c]), float(curv.T[r, c])))

    for tx, ty, val in targets:
        is_pos = val >= 0
        col = DARK_TEAL if is_pos else DARK_MAGENTA
        ls = "-" if is_pos else (0, (3.2, 2.0))
        mk = "o" if is_pos else "D"
        rad = 0.16 if (tx * ty >= 0) else -0.16
        ax_a.add_patch(FancyArrowPatch((0, 0), (tx, ty), connectionstyle=f"arc3,rad={rad}",
                                       arrowstyle="-", lw=2.9, color="white", zorder=5))
        ax_a.add_patch(FancyArrowPatch((0, 0), (tx, ty), connectionstyle=f"arc3,rad={rad}",
                                       arrowstyle="-", lw=1.55, ls=ls, color=col, zorder=6))
        ax_a.scatter([tx], [ty], s=28 if is_pos else 24, marker=mk, fc=col, ec="white", lw=0.8, zorder=7)

    ax_a.scatter([0], [0], s=36, fc=INK, ec="white", lw=0.9, zorder=8)

    ax_a.set_xlim(-half - 0.5, half + 0.5)
    ax_a.set_ylim(-half - 0.5, half + 0.5)
    ax_a.set_aspect("equal")
    ax_a.set_xticks([-12, -6, 0, 6, 12])
    ax_a.set_yticks([-12, -6, 0, 6, 12])
    ax_a.set_xlabel(r"Displacement $z_1$")
    ax_a.set_ylabel(r"Displacement $z_2$")
    for sp in ("top", "right"):
        ax_a.spines[sp].set_visible(True)
        ax_a.spines[sp].set_linewidth(0.7)
    panel_tag(ax_a, "(a)", x=-0.18, y=1.025)

    cb = fig.colorbar(im, cax=cax, ticks=[-1, -0.5, 0, 0.5, 1])
    cb.outline.set_linewidth(0.65)
    cb.ax.tick_params(labelsize=7.3, length=2.5, width=0.65, pad=2.5)
    cb.set_label(r"$\cos(\theta_0-\theta_z)$", fontsize=8.3, labelpad=4)
    cax.annotate("Harmonic", xy=(0.5, 1.005), xytext=(0.5, 1.095),
                 xycoords="axes fraction", textcoords="axes fraction",
                 fontsize=7.3, color=GRAY, ha="center", va="bottom",
                 arrowprops=dict(arrowstyle="->", color=GRAY, lw=0.7, shrinkA=1, shrinkB=1))

    # Only growth rates are shown. Suppress numerical scales and all intercepts.
    X = np.geomspace(32.0, 3200.0, 400)  # schematic coordinate ln r
    lower, upper = X/8, X
    slow = 0.5*np.log(X)
    ax_b.fill_between(X, lower, upper, color=SOFT_TEAL, alpha=0.88)
    ax_b.plot(X, upper, color=DARK_BLUE, lw=1.35, ls=":")
    ax_b.plot(X, lower, color=DARK_TEAL, lw=1.55)
    ax_b.plot(X, slow, color=DARK_MAGENTA, lw=1.5, ls=DASH)
    ax_b.text(72, 145, r"$\ln r$", color=DARK_BLUE, rotation=25, va="center")
    ax_b.text(945, 53, r"$\alpha\,\ln r$", color=DARK_TEAL, rotation=25,
              ha="center", va="center")
    ax_b.text(286, 101, "XY bounds", color=DARK_TEAL, ha="center",
              va="center", fontweight="bold")
    ax_b.text(440, 6.8, r"$\eta_\ell\,\ln\ln r$", color=DARK_MAGENTA, ha="center")
    ax_b.text(530, 1.08, "Logarithmic law", color=DARK_MAGENTA, ha="center")
    ax_b.set_xscale("log")
    ax_b.set_yscale("log")
    ax_b.set_xlim(X[0], X[-1])
    ax_b.set_ylim(0.60, 3800)
    ax_b.set_xticks([])
    ax_b.set_yticks([])
    ax_b.minorticks_off()
    ax_b.set_xlabel(r"Logarithmic separation $\ln r$")
    ax_b.set_ylabel(r"$-\ln C(r)$")
    panel_tag(ax_b, "(b)", x=-0.13, y=1.025)

    save_all(fig, "fig1_mechanism")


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


def style_log2_axis(ax, ticks, limits):
    ax.set_xscale("log", base=2)
    ax.set_xlim(*limits)
    ax.set_xticks(ticks)
    ax.set_xticklabels([str(i) for i in ticks])
    ax.xaxis.set_minor_locator(FixedLocator([1.5 * t for t in ticks if 1.5 * t < limits[1]]))
    ax.xaxis.set_minor_formatter(NullFormatter())
    ax.yaxis.set_minor_locator(AutoMinorLocator(2))


def make_fig2():
    """Finite-square shell curvature and the compact-to-Gaussian correlation ratio."""
    d64, d128 = load_summary(64), load_summary(128)
    pd.concat([d64, d128]).to_csv(DATA_DIR / "torus_summary.csv", index=False,
                                  float_format="%.12g", lineterminator="\n")

    fig, (ax_a, ax_b) = plt.subplots(1, 2, figsize=(178 / 25.4, 78 / 25.4))
    fig.subplots_adjust(left=0.075, right=0.98, bottom=0.16, top=0.91, wspace=0.28)

    # --- Panel (a): Long-bond shell curvature ---
    style_log2_axis(ax_a, [1, 2, 4, 8, 16, 32], (0.86, 51.0))
    ax_a.set_ylim(0.0, 1.68)
    ax_a.set_yticks([0.0, 0.4, 0.8, 1.2, 1.6])
    ax_a.set_xlabel(r"Inner shell radius $m$")
    ax_a.set_ylabel(r"Shell curvature $D_L(m)$")

    harm = d128.loc[d128.K == 1.0].sort_values("radius")
    ax_a.axhline(pi / 2.0, color=LIGHT_GRAY, lw=0.85, ls=":", zorder=0)
    ax_a.text(46.0, pi / 2.0 + 0.02, r"$\pi/2$", color=GRAY, fontsize=7.6, ha="right", va="bottom")

    ax_a.plot(harm.radius, harm.D_harmonic, ls=DASH, lw=1.25, color=INK, zorder=2)
    ax_a.text(1.18, 1.49, "Harmonic", color=INK, fontsize=8.0, fontweight="bold")
    ax_a.annotate("", xy=(14.0, 1.03), xytext=(14.0, 1.50),
                  arrowprops=dict(arrowstyle="<->", color=GRAY, lw=0.75))
    ax_a.text(15.7, 1.27, "Reduced\ncurvature", color=GRAY, fontsize=7.2, ha="left", va="center")

    for K, (color, label_color, marker) in SERIES.items():
        sub = d128.loc[(d128.K == K) & (d128.radius.isin(PLOT_RADII_128))].sort_values("radius")
        y = sub.D.values
        ax_a.plot(sub.radius, y, lw=1.0, color=color, zorder=3)
        ax_a.errorbar(sub.radius, y, yerr=[y - sub.D_lo.values, sub.D_hi.values - y],
                      ls="none", marker=marker, ms=3.8, mfc=color, mec=INK, mew=0.4,
                      ecolor=INK, elinewidth=0.65, capsize=1.6, zorder=4)

        # L=64 open markers WITH matching 95% Student-t error bars
        sub64 = d64.loc[(d64.K == K) & (d64.radius.isin(PLOT_RADII_64))].sort_values("radius")
        y64 = sub64.D.values
        ax_a.errorbar(sub64.radius, y64, yerr=[y64 - sub64.D_lo.values, sub64.D_hi.values - y64],
                      ls="none", marker=marker, ms=4.8, mfc="none", mec=label_color, mew=0.78,
                      ecolor=label_color, elinewidth=0.65, capsize=1.6, alpha=0.90, zorder=5)

        ax_a.annotate(f"{K:.1f}", (31.0, y[-1]), xytext=(4.3, 0), textcoords="offset points",
                      ha="left", va="center", color=label_color, fontsize=7.8, fontweight="bold")

    ax_a.text(40.0, 1.10, r"$K$", color=INK, ha="center", fontsize=8.0, fontweight="bold")
    ax_a.legend(handles=[
        Line2D([], [], color=INK, marker="o", ms=3.8, mfc=INK, mec=INK, lw=0.9, label=r"$L=128$"),
        Line2D([], [], color="none", marker="o", ms=4.6, mfc="none", mec=INK, mew=0.8, label=r"$L=64$"),
    ], loc="lower left", fontsize=7.5, borderaxespad=0.35, labelspacing=0.28, handletextpad=0.4)
    panel_tag(ax_a, "(a)", x=-0.15, y=1.03)

    # Each point uses the Gaussian reference at its own L. The two sizes
    # share a marker shape for each K, with open markers at the smaller size.
    style_log2_axis(ax_b, [1, 2, 4, 8, 16, 32], (0.86, 51.0))
    ax_b.set_ylim(0.24, 1.065)
    ax_b.set_yticks([.3, .4, .5, .6, .7, .8, .9, 1])
    ax_b.set_xlabel(r"Spin separation $r$")
    ax_b.set_ylabel(r"Correlation ratio $C_L(r)/C_{\rm harm,L}(r)$")
    ax_b.axhline(1., color=GRAY, lw=.85, ls=DASH)
    for K, (color, label_color, marker) in SERIES.items():
        for tab, points, filled in [(d128, PLOT_RADII_128, True), (d64, PLOT_RADII_64, False)]:
            sub = tab.loc[(tab.K == K) & tab.radius.isin(points)]
            y = sub.ratio.values
            if filled:
                ax_b.plot(sub.radius, y, color=color, lw=1., zorder=3)
                ax_b.annotate(f"{K:.1f}", (31, y[-1]), xytext=(4.3, 0),
                              textcoords="offset points", va="center",
                              color=label_color, fontsize=7.8, fontweight="bold")
            ax_b.errorbar(sub.radius, y, yerr=[y-sub.ratio_lo.values, sub.ratio_hi.values-y],
                          ls="none", marker=marker, ms=3.8 if filled else 4.8,
                          mfc=color if filled else "none", mec=INK if filled else label_color,
                          mew=.4 if filled else .78, ecolor=INK if filled else label_color,
                          elinewidth=.65, capsize=1.6, zorder=4 if filled else 5)
    ax_b.text(40, 1.018, r"$K$", color=INK, ha="center", fontsize=8, fontweight="bold")
    panel_tag(ax_b, "(b)", x=-0.15, y=1.03)
    save_all(fig, "fig2_torus_data")


def make_fig3():
    """Radial profiles, summability of shell weights and the trial-field cap."""
    fig = plt.figure(figsize=(178 / 25.4, 84 / 25.4))
    gs = GridSpec(2, 2, height_ratios=[1.0, 1.15], width_ratios=[1, 1],
                  hspace=0.46, wspace=0.28,
                  left=0.078, right=0.982, bottom=0.140, top=0.885)

    ax_prof = fig.add_subplot(gs[0, 0])
    ax_boot = fig.add_subplot(gs[1, 0])
    ax_c = fig.add_subplot(gs[:, 1])

    # --- Panel (a): Exact normalized single-peak radial profiles ---
    R = 1e4
    rho = np.geomspace(1.0, R, 400)
    H = 1.0 + np.log(rho)
    HR = 1.0 + log(R)
    l_norm = (log(R) - np.log(rho)) / log(R)
    f_norm = (log(HR) - np.log(H)) / log(HR)

    ax_prof.fill_between(rho, l_norm, f_norm, color=SOFT_TEAL, alpha=0.55, zorder=1)
    ax_prof.plot(rho, l_norm, color=VIOLET, lw=1.45, ls=DASH, label=r"Outer $\ell_R$", zorder=3)
    ax_prof.plot(rho, f_norm, color=DARK_TEAL, lw=1.75, label=r"Inner/mid $f_R$", zorder=4)
    ax_prof.set_xscale("log")
    ax_prof.set_xlim(1.0, R)
    ax_prof.set_ylim(-0.04, 1.08)
    ax_prof.set_xticks([1, 10, 100, 1000, 10000])
    ax_prof.set_xticklabels([r"$1$", r"$10$", r"$10^2$", r"$10^3$", r"$10^4$"])
    ax_prof.set_yticks([0, 0.5, 1.0])
    ax_prof.set_xlabel(r"Radius $\rho$", labelpad=2.0)
    ax_prof.set_ylabel("Field profile")
    ax_prof.legend(loc="lower left", fontsize=7.5, borderaxespad=0.25, labelspacing=0.22,
                   handlelength=1.7, handletextpad=0.4)
    panel_tag(ax_prof, "(a)", x=-0.17, y=1.07)

    # Plot the exact partial sums, avoiding any assumed physical exponents.
    j = np.arange(1, 129, dtype=float)
    for q, col, ls, label in [(1, DARK_MAGENTA, DASH, "1"),
                               (1.5, DARK_VIOLET, "-.", "3/2"),
                               (2, DARK_TEAL, "-", "2")]:
        sums = np.cumsum(j**(-q))
        ax_boot.plot(j, sums, color=col, lw=1.45, ls=ls)
        ax_boot.text(150, sums[-1], rf"$q={label}$", fontsize=7.6, va="center", color=col)
    style_log2_axis(ax_boot, [1, 4, 16, 64, 128], (.95, 360))
    ax_boot.set_ylim(.65, 6)
    ax_boot.set_yticks([1, 3, 5])
    ax_boot.set_ylabel(r"Partial sum $S_q$")
    ax_boot.set_xlabel(r"Number of shells $n$", labelpad=2.0)
    panel_tag(ax_boot, "(b)", x=-0.17, y=1.04)

    # Panel (c) shows a trial-field radius, independent of any crossover fit.

    ratios = [(2, BLUE), (4, VIOLET), (8, MAGENTA)]
    for ratio, col in ratios:
        # Stop each curve where it reaches the top of the displayed range.
        sigma_c = np.linspace(1.875, 2 - np.log10(ratio) / 31, 800)
        log10_M = np.log10(ratio) / (2.0 - sigma_c)
        ax_c.plot(sigma_c, log10_M, color=col, lw=1.75 if ratio == 4 else 1.25,
                  ls="-" if ratio == 4 else DASH, zorder=3 if ratio == 4 else 2)

    # Exact benchmark pin: sigma = 15/8, G/g = 4 => M = 65,536 (details in caption)
    m_bench = np.log10(65536.0)
    ax_c.scatter([1.875], [m_bench], s=38, fc=VIOLET, ec="white", lw=0.9, zorder=6)
    ax_c.annotate(r"$M = 65\,536$", xy=(1.875, m_bench), xytext=(1.912, 2.0),
                  color=DARK_VIOLET, fontsize=7.8, fontweight="bold", ha="left", va="center",
                  arrowprops=dict(arrowstyle="->", color=DARK_VIOLET, lw=0.85,
                                  connectionstyle="arc3,rad=-0.18", shrinkB=4))

    ax_c.legend(handles=[Line2D([], [], color=col, lw=1.65,
                              ls="-" if ratio == 4 else DASH, label=rf"$G/g={ratio}$")
                         for ratio, col in reversed(ratios)],
                loc="upper left", fontsize=8.0, handlelength=2.5, labelspacing=.45)

    ax_c.axvline(2.0, ymax=.985, color=DARK_TEAL, lw=1.15, ls=":", zorder=1)

    ax_c.set_xlim(1.868, 2.002)
    ax_c.set_ylim(0.0, 31.0)
    ax_c.set_xticks([1.875, 1.90, 1.925, 1.95, 1.975, 2.00])
    ax_c.set_xticklabels(["1.875", "1.90", "1.925", "1.95", "1.975", "2.00"])
    ax_c.set_yticks([0, 5, 10, 15, 20, 25, 30])
    ax_c.yaxis.set_minor_locator(AutoMinorLocator(5))
    ax_c.set_xlabel(r"Tail decay exponent $\sigma$")
    ax_c.set_ylabel(r"Trial radius $\log_{10} M$")

    ax_top = ax_c.twiny()
    ax_top.spines["top"].set_visible(True)
    ax_top.spines["top"].set_linewidth(0.72)
    ax_top.spines["right"].set_visible(False)
    ax_top.set_xlim(ax_c.get_xlim())
    ax_top.set_xticks([1.875, 1.90, 1.95, 2.00])
    ax_top.set_xticklabels([r"$1/8$", r"$0.10$", r"$0.05$", r"$0$"], fontsize=7.5)
    ax_top.tick_params(direction="in", length=3.0, width=0.68, pad=4.8)
    ax_top.set_xlabel(r"Detuning $\delta = 2 - \sigma$", fontsize=8.3, labelpad=4.0)

    panel_tag(ax_c, "(c)", x=-0.16, y=1.10)
    save_all(fig, "fig3_bootstrap_boundary")


def main():
    set_prl_style()
    make_fig1()
    make_fig2()
    make_fig3()


if __name__ == "__main__":
    main()
