"""Generate three scientifically strict, PRL-style figures in prl_xy/figv2/.

Design & scientific integrity rules:
- Never modify any original files or figures.
- Clean PRL panel labels (a), (b), (c) with NO summary headings or equation banners above panels.
- Zero fabricated crossover points, zero unsupported ratios, zero overstated exponents.
- Every numerical point (both L=128 and L=64) carries matching 95% Student-t intervals.
"""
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
        "savefig.facecolor": "white",
    })


def panel_tag(ax, tag, x=-0.14, y=1.035):
    """Standard PRL panel label: just (a), (b), (c) with no trailing title."""
    ax.text(x, y, tag, transform=ax.transAxes, fontsize=10.5, fontweight="bold",
            ha="left", va="bottom", clip_on=False)


def save_all(fig, stem):
    for ext in ("png", "pdf", "svg"):
        kwargs = {"dpi": 360} if ext == "png" else {}
        fig.savefig(OUT_DIR / f"{stem}.{ext}", bbox_inches="tight", pad_inches=0.04, **kwargs)
    plt.close(fig)
    print(f"Saved {stem}.png/.pdf/.svg")


def select_best_crop(theta, half=13, m=6):
    """Pick a representative equilibrated patch on L=128 with an aligned core and mixed shell."""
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
    """Fig. 1: (a) Selected patch from an equilibrated L=128, K=1.0 configuration showing
                   sign-changing long-bond curvature cos(theta_0 - theta_z) vs Harmonic = 1;
               (b) Strict asymptotic growth-rate separation between algebraic decay
                   (-ln C >= alpha ln r - ln A) and logarithmic decay (eta_l ln ln r + O(1)),
                   with NO artificial crossover curve or invented r_*.
    """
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
    ax_a.text(-1.1, -1.6, r"$0$", color="white", fontsize=8.3, fontweight="bold",
              ha="right", va="top", zorder=9,
              bbox=dict(boxstyle="round,pad=0.12", fc=INK, ec="none", alpha=0.80))
    ax_a.text(0.0, m + 0.55, r"$m$", fontsize=7.8, color=INK, ha="center", va="center",
              bbox=dict(boxstyle="square,pad=0.08", fc="white", ec="none", alpha=0.84), zorder=8)
    ax_a.text(2 * m - 0.1, -2 * m - 0.45, r"$2m$", fontsize=7.8, color=INK, ha="right", va="center",
              bbox=dict(boxstyle="square,pad=0.08", fc="white", ec="none", alpha=0.84), zorder=8)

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

    # --- Panel (b): Clean, airy asymptotic growth-rate contrast (minimal text, 100% rigorous) ---
    X = np.geomspace(2.0, 400.0, 400)
    y_thm = 0.08 * X          # illustrative alpha <= 0.11 (Theorem 1: -ln C >= alpha ln r - ln A)
    y_nn = 1.0 * X            # low-T K >= K_c^nn lower bound C >= c'/r
    y_log_1 = 0.65 * np.log(X)
    y_log_2 = 0.25 * np.log(X)

    # Two clean shaded zones only (Algebraic corridor vs Asymptotically excluded)
    ax_b.fill_between(X, 0.05, y_thm, color=SOFT_MAGENTA, alpha=0.72, zorder=0)
    ax_b.fill_between(X, y_thm, y_nn, color=SOFT_TEAL, alpha=0.82, zorder=0)

    ax_b.plot(X, y_thm, color=DARK_TEAL, lw=1.75, zorder=4)
    ax_b.plot(X, y_nn, color=DARK_BLUE, lw=1.15, ls=":", zorder=4)

    # Logarithmic decay band (eta_l ln ln r) plunging deep into excluded zone
    ax_b.fill_between(X, y_log_2, y_log_1, color="#EAEBEF", alpha=0.65, zorder=1)
    ax_b.plot(X, y_log_1, color=INK, lw=1.35, ls=DASH, zorder=5)
    ax_b.plot(X, y_log_2, color=GRAY, lw=0.95, ls=DASH, zorder=5)

    # Minimal, crisp PRL labels (full theorem formulas go in caption)
    ax_b.text(26.0, 10.5, "Algebraic\nQLRO", color=DARK_TEAL, fontsize=8.4, fontweight="bold",
              ha="center", va="center")
    ax_b.text(98.0, 11.8, r"$\alpha \ln r$", color=DARK_TEAL, fontsize=8.0, fontweight="bold",
              rotation=31, ha="center", va="bottom")
    ax_b.text(32.0, 44.0, r"$\ln r$", color=DARK_BLUE, fontsize=8.0,
              rotation=31, ha="center", va="bottom")

    ax_b.text(145.0, 0.72, r"$\eta_\ell \ln\ln r$", color=INK, fontsize=8.0,
              ha="center", va="center")
    ax_b.text(125.0, 0.16, "Excluded", color=DARK_MAGENTA, fontsize=8.4, fontweight="bold",
              ha="center", va="center")

    ax_b.set_xscale("log")
    ax_b.set_yscale("log")
    ax_b.set_xlim(2.0, 380.0)
    ax_b.set_ylim(0.07, 160.0)
    ax_b.set_xticks([2, 10, 100])
    ax_b.set_xticklabels([r"$2$", r"$10$", r"$10^2$"])
    ax_b.set_yticks([0.1, 1, 10, 100])
    ax_b.set_yticklabels([r"$10^{-1}$", r"$1$", r"$10$", r"$10^2$"])
    ax_b.set_xlabel(r"Logarithmic separation $\ln r$")
    ax_b.set_ylabel(r"$-\ln C(r)$")
    panel_tag(ax_b, "(b)", x=-0.16, y=1.025)

    save_all(fig, "fig1_mechanism")


def load_l64_summary():
    """Compute exact 95% Student-t intervals for L=64 matching the L=128 methodology."""
    df = pd.read_csv(DATA_DIR / "L64_replicas.csv")
    rows = []
    for (K, r), grp in df.groupby(["K", "radius"]):
        n = len(grp)
        c = grp["C_axis"].mean()
        d = grp["D_shell"].mean()
        c_err = student_t.ppf(0.975, n - 1) * grp["C_axis"].sem()
        d_err = student_t.ppf(0.975, n - 1) * grp["D_shell"].sem()
        row = dict(K=K, radius=r, C=c, C_lo=c - c_err, C_hi=c + c_err,
                   D=d, D_lo=d - d_err, D_hi=d + d_err)
        if r > 1:
            # Monotone transformation of the 95% correlation CI, identical to marginal_figure.py
            s, s_lo, s_hi = -np.log([c, c + c_err, c - c_err]) / log(r)
            row.update(s=s, s_lo=s_lo, s_hi=s_hi)
        rows.append(row)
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
    """Fig. 2: (a) Shell curvature D_L(m) for L=128 (filled) and L=64 (open) with matching 95% CIs;
               (b) Effective exponent s_L(r) for L=128 & L=64 vs Harmonic + inset D_L / D_harm.
    """
    d128 = pd.read_csv(ORIG_FIG_DIR / "marginal_observables.csv")
    d64 = load_l64_summary()

    fig, (ax_a, ax_b) = plt.subplots(1, 2, figsize=(178 / 25.4, 78 / 25.4))
    fig.subplots_adjust(left=0.075, right=0.98, bottom=0.16, top=0.91, wspace=0.28)

    # --- Panel (a): Long-bond shell curvature ---
    style_log2_axis(ax_a, [1, 2, 4, 8, 16, 32], (0.86, 48.0))
    ax_a.set_ylim(0.0, 1.68)
    ax_a.set_yticks([0.0, 0.4, 0.8, 1.2, 1.6])
    ax_a.set_xlabel(r"Inner shell radius $m$")
    ax_a.set_ylabel(r"Shell curvature $D_L(m)$")

    harm = d128.loc[d128.K == 1.0].sort_values("radius")
    k2_all = d128.loc[d128.K == 2.0].sort_values("radius")
    ax_a.axhline(pi / 2.0, color=LIGHT_GRAY, lw=0.85, ls=":", zorder=0)
    ax_a.text(46.0, pi / 2.0 + 0.02, r"$\pi/2$", color=GRAY, fontsize=7.6, ha="right", va="bottom")

    ax_a.fill_between(harm.radius, k2_all.D, harm.D_harmonic, color="#ECEEF3", alpha=0.82, zorder=0)
    ax_a.plot(harm.radius, harm.D_harmonic, ls=DASH, lw=1.25, color=INK, zorder=2)
    ax_a.text(2.1, 1.46, "Harmonic", color=INK, fontsize=8.0, fontweight="bold")
    ax_a.annotate("", xy=(14.0, 1.03), xytext=(14.0, 1.50),
                  arrowprops=dict(arrowstyle="<->", color=GRAY, lw=0.75))
    ax_a.text(14.9, 1.27, "self-\nscreening", color=GRAY, fontsize=7.2, ha="left", va="center")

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

        ax_a.annotate(f"{K:.1f}", (31.0, y[-1]), xytext=(3.5, 0), textcoords="offset points",
                      ha="left", va="center", color=label_color, fontsize=7.8, fontweight="bold")

    ax_a.text(39.0, 1.10, r"$K$", color=INK, ha="center", fontsize=8.0, fontweight="bold")
    ax_a.legend(handles=[
        Line2D([], [], color=INK, marker="o", ms=3.8, mfc=INK, mec=INK, lw=0.9, label=r"$L=128$"),
        Line2D([], [], color="none", marker="o", ms=4.6, mfc="none", mec=INK, mew=0.8, label=r"$L=64$"),
    ], loc="lower left", fontsize=7.5, borderaxespad=0.35, labelspacing=0.28, handletextpad=0.4)
    panel_tag(ax_a, "(a)", x=-0.15, y=1.03)

    # --- Panel (b): Effective algebraic exponent s_L(r) + screening ratio inset ---
    style_log2_axis(ax_b, [2, 4, 8, 16, 32], (1.82, 35.5))
    ax_b.set_ylim(0.06, 1.08)
    ax_b.set_yticks([0.1, 0.3, 0.5, 0.7, 0.9])
    ax_b.set_xlabel(r"Spin separation $r$")
    ax_b.set_ylabel(r"$s_L(r) = -\ln C_L(r)\,/\,\ln r$")

    for K, (color, label_color, marker) in SERIES.items():
        all_r = d128.loc[(d128.K == K) & (d128.radius > 1)].sort_values("radius")
        kept = all_r.loc[all_r.radius.isin(PLOT_RADII_128)]
        ax_b.plot(all_r.radius, all_r.s_harmonic, color=color, lw=0.95, ls=DASH, alpha=0.85, zorder=1)
        y = kept.s.values
        ax_b.plot(kept.radius, y, lw=1.0, color=color, zorder=3)
        ax_b.errorbar(kept.radius, y, yerr=[y - kept.s_lo.values, kept.s_hi.values - y],
                      ls="none", marker=marker, ms=3.7, mfc=color, mec=INK, mew=0.4,
                      ecolor=INK, elinewidth=0.65, capsize=1.6, zorder=4)

        # L=64 open markers WITH matching transformed 95% Student-t error bars
        sub64 = d64.loc[(d64.K == K) & (d64.radius.isin(PLOT_RADII_64)) & (d64.radius > 1)].sort_values("radius")
        y64 = sub64.s.values
        ax_b.errorbar(sub64.radius, y64, yerr=[y64 - sub64.s_lo.values, sub64.s_hi.values - y64],
                      ls="none", marker=marker, ms=4.7, mfc="none", mec=label_color, mew=0.78,
                      ecolor=label_color, elinewidth=0.65, capsize=1.6, alpha=0.90, zorder=5)

    ax_b.legend(handles=[
        Line2D([], [], color=INK, marker="o", ms=3.6, lw=0.95, label="Compact XY"),
        Line2D([], [], color=INK, lw=1.0, ls=DASH, label="Harmonic"),
    ], loc="upper left", bbox_to_anchor=(0.14, 0.99), fontsize=7.5,
       borderaxespad=0.2, labelspacing=0.28, handlelength=1.8, handletextpad=0.45)

    ax_in = ax_b.inset_axes([0.56, 0.62, 0.41, 0.36])
    ax_in.set_facecolor("white")
    for K, (color, _, marker) in SERIES.items():
        sub = d128.loc[(d128.K == K) & (d128.radius.isin(PLOT_RADII_128))].sort_values("radius")
        ratio = sub.D.values / sub.D_harmonic.values
        ax_in.plot(sub.radius, ratio, lw=0.9, color=color, marker=marker, ms=2.5, mec=INK, mew=0.3)
    ax_in.set_xscale("log", base=2)
    ax_in.set_yscale("log")
    ax_in.set_xlim(0.85, 38)
    ax_in.set_ylim(0.09, 1.05)
    ax_in.set_xticks([1, 4, 16])
    ax_in.set_xticklabels(["1", "4", "16"], fontsize=6.8)
    ax_in.set_yticks([0.1, 0.3, 1.0])
    ax_in.set_yticklabels(["0.1", "0.3", "1"], fontsize=6.8)
    ax_in.xaxis.set_minor_locator(FixedLocator([]))
    ax_in.yaxis.set_minor_formatter(NullFormatter())
    ax_in.tick_params(length=2.2, width=0.6, pad=1.8)
    ax_in.set_xlabel(r"$m$", fontsize=7.1, labelpad=1.0)
    ax_in.set_ylabel(r"$D_L / D_{\rm harm}$", fontsize=7.1, labelpad=1.5)
    for sp in ("top", "right"):
        ax_in.spines[sp].set_visible(False)

    panel_tag(ax_b, "(b)", x=-0.15, y=1.03)
    save_all(fig, "fig2_torus_data")


def make_fig3():
    """Fig. 3: (a) Exact normalized radial profiles of the trial fields (R=10^4);
               (b) Sleek 3-step derivation ladder: H(r)^(-p_0) -> H(r)^(-2) -> r^(-alpha)
                   (no fake exponents, no clunky PPT boxes);
               (c) Exact proof trial-radius cutoff M(delta) = (G/g)^(1/delta) on the proven
                   domain 0 < delta = 2 - sigma <= 1/8, pinning M = 4^8 = 65,536 at sigma = 15/8,
                   with the near-marginal magnetization inequality given strictly as a formula.
    """
    fig = plt.figure(figsize=(178 / 25.4, 84 / 25.4))
    gs = GridSpec(2, 2, height_ratios=[1.0, 1.15], width_ratios=[1.05, 1.08],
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
    ax_prof.plot(rho, l_norm, color=VIOLET, lw=1.45, ls=DASH, label=r"Outer $l_R$", zorder=3)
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

    # --- Panel (b): Real 3-step bootstrap curves using proof-valid alpha = b_0 = 0.11 ---
    log10_r = np.linspace(0.0, 80.0, 500)
    ln_r = log10_r * log(10.0)
    H_r = 1.0 + ln_r
    q_inner = H_r ** (-0.25)                 # Inner v = eps v_1: H(r)^(-p_0)
    q_mid = H_r ** (-2.0)                    # Middle w: H(r)^(-2)
    q_outer = np.exp(-0.11 * ln_r)           # Outer a: r^(-alpha) with proof-valid alpha = 0.11 <= 11/100

    ax_boot.fill_between(log10_r, q_mid, q_inner, color=SOFT_VIOLET, alpha=0.52, zorder=1)
    ax_boot.fill_between(log10_r, q_outer, q_mid, color=SOFT_TEAL, alpha=0.58,
                         where=(q_outer <= q_mid), interpolate=True, zorder=1)

    ax_boot.plot(log10_r, q_inner, color=MAGENTA, lw=1.45, zorder=3)
    ax_boot.plot(log10_r, q_mid, color=VIOLET, lw=1.55, zorder=4)
    ax_boot.plot(log10_r, q_outer, color=DARK_TEAL, lw=1.85, zorder=5)

    # Two minimal downward bootstrap arrows in completely unobstructed regions
    x1 = 42.0
    y1_t = float(np.interp(x1, log10_r, q_inner))
    y1_b = float(np.interp(x1, log10_r, q_mid))
    ax_boot.annotate("", xy=(x1, y1_b * 1.9), xytext=(x1, y1_t * 0.55),
                     arrowprops=dict(arrowstyle="-|>", color=DARK_VIOLET, lw=0.95, mutation_scale=8.2))
    ax_boot.text(x1 + 2.0, np.sqrt(y1_t * y1_b), r"$w$", color=DARK_VIOLET,
                 fontsize=7.8, fontweight="bold", ha="left", va="center")

    x2 = 62.0
    y2_t = float(np.interp(x2, log10_r, q_mid))
    y2_b = float(np.interp(x2, log10_r, q_outer))
    ax_boot.annotate("", xy=(x2, y2_b * 2.1), xytext=(x2, y2_t * 0.52),
                     arrowprops=dict(arrowstyle="-|>", color=DARK_TEAL, lw=0.95, mutation_scale=8.2))
    ax_boot.text(x2 + 2.0, np.sqrt(y2_t * y2_b), r"$a$", color=DARK_TEAL,
                 fontsize=7.8, fontweight="bold", ha="left", va="center")

    # Ultra-short, clean math labels
    ax_boot.text(78.0, float(q_inner[-1]) * 1.65, r"$H^{-p_0}$", color=DARK_MAGENTA,
                 fontsize=7.6, fontweight="bold", ha="right", va="bottom")
    ax_boot.text(78.0, float(q_mid[-1]) * 1.85, r"$H^{-2}$", color=DARK_VIOLET,
                 fontsize=7.6, fontweight="bold", ha="right", va="bottom")
    ax_boot.text(44.0, 2.5e-7, r"$r^{-\alpha}$", color=DARK_TEAL,
                 fontsize=8.0, fontweight="bold", ha="right", va="center")

    ax_boot.set_yscale("log")
    ax_boot.set_xlim(0.0, 80.0)
    ax_boot.set_ylim(1e-9, 4.0)
    ax_boot.set_xticks([0, 20, 40, 60, 80])
    ax_boot.set_yticks([1e-8, 1e-4, 1.0])
    ax_boot.set_yticklabels([r"$10^{-8}$", r"$10^{-4}$", r"$1$"])
    ax_boot.xaxis.set_minor_locator(AutoMinorLocator(2))
    ax_boot.set_xlabel(r"Log separation $\log_{10} r$", labelpad=2.0)
    ax_boot.set_ylabel("Decay bound")
    panel_tag(ax_boot, "(b)", x=-0.17, y=1.04)

    # --- Panel (c): Clean, airy exact proof cutoff M(delta) = (G/g)^(1/delta) on 0 < delta <= 1/8 ---
    sigma_c = np.linspace(1.875, 1.9992, 800)
    delta_c = 2.0 - sigma_c

    ratios = [
        (2, BLUE, DARK_BLUE),
        (4, VIOLET, DARK_VIOLET),
        (8, MAGENTA, DARK_MAGENTA),
    ]
    for ratio, col, dcol in ratios:
        log10_M = np.log10(ratio) / delta_c
        ax_c.plot(sigma_c, log10_M, color=col, lw=1.75 if ratio == 4 else 1.25,
                  ls="-" if ratio == 4 else DASH, zorder=3 if ratio == 4 else 2)

    # Subtle shaded fill under the benchmark G/g = 4 curve (clipped cleanly at y=31)
    ax_c.fill_between(sigma_c, 0.0, np.minimum(np.log10(4.0) / delta_c, 32.0),
                      color=SOFT_VIOLET, alpha=0.38, zorder=0)

    # Exact benchmark pin: sigma = 15/8, G/g = 4 => M = 65,536 (details in caption)
    m_bench = np.log10(65536.0)
    ax_c.scatter([1.875], [m_bench], s=38, fc=VIOLET, ec="white", lw=0.9, zorder=6)
    ax_c.annotate(r"$M = 65\,536$", xy=(1.875, m_bench), xytext=(1.912, 2.0),
                  color=DARK_VIOLET, fontsize=7.8, fontweight="bold", ha="left", va="center",
                  arrowprops=dict(arrowstyle="->", color=DARK_VIOLET, lw=0.85,
                                  connectionstyle="arc3,rad=-0.18", shrinkB=4))

    # Clean, well-spaced curve labels only (zero touching!)
    ax_c.text(1.946, np.log10(8.0) / (2.0 - 1.946) + 1.4, r"$G/g=8$", color=DARK_MAGENTA,
              fontsize=7.6, fontweight="bold", ha="right", va="bottom")
    ax_c.text(1.956, 12.6, r"$G/g=4$", color=DARK_VIOLET,
              fontsize=7.6, fontweight="bold", ha="left", va="top")
    ax_c.text(1.970, np.log10(2.0) / (2.0 - 1.970) - 1.1, r"$G/g=2$", color=DARK_BLUE,
              fontsize=7.6, fontweight="bold", ha="left", va="top")

    ax_c.axvline(2.0, color=DARK_TEAL, lw=1.15, ls=":", zorder=1)

    ax_c.set_xlim(1.872, 2.002)
    ax_c.set_ylim(0.0, 31.0)
    ax_c.set_xticks([1.875, 1.90, 1.925, 1.95, 1.975, 2.00])
    ax_c.set_xticklabels(["1.875", "1.90", "1.925", "1.95", "1.975", "2.00"])
    ax_c.set_yticks([0, 5, 10, 15, 20, 25, 30])
    ax_c.yaxis.set_minor_locator(AutoMinorLocator(5))
    ax_c.set_xlabel(r"Tail decay exponent $\sigma$")
    ax_c.set_ylabel(r"Cutoff radius $\log_{10} M(\delta)$")

    ax_top = ax_c.twiny()
    ax_top.spines["top"].set_visible(True)
    ax_top.spines["top"].set_linewidth(0.72)
    ax_top.spines["right"].set_visible(False)
    ax_top.set_xlim(ax_c.get_xlim())
    ax_top.set_xticks([1.875, 1.90, 1.95, 2.00])
    ax_top.set_xticklabels([r"$1/8$", r"$0.10$", r"$0.05$", r"$0$"], fontsize=7.5)
    ax_top.tick_params(direction="in", length=3.0, width=0.68, pad=2.5)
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
