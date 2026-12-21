"""Render the three figures from the archived torus summary and spin snapshot."""
import os
from math import log, pi
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.lines import Line2D
from matplotlib.patches import FancyArrowPatch, Rectangle
from matplotlib.ticker import AutoMinorLocator, FixedLocator, NullFormatter
import numpy as np
import pandas as pd

OUT_DIR = Path(__file__).resolve().parent
DATA_DIR = OUT_DIR / "data"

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
    """Draw a panel identifier in axes coordinates."""
    ax.text(x, y, tag, transform=ax.transAxes, fontsize=10.5, fontweight="bold",
            ha="left", va="bottom", clip_on=False)


def save_all(fig, stem):
    # Optional final-size geometry audit for installations with the audit toolkit.
    if os.getenv("XY_FIGURE_QA") and len(fig.axes) > 1:
        from audit_panel_alignment import require_matplotlib_panel_alignment
        panels = {"fig1_mechanism": [0, 2], "fig2_torus_data": [0, 1],
                  "fig3_rotations_boundary": [0, 1, 2, 3]}[stem]
        require_matplotlib_panel_alignment(
            fig, axes=[fig.axes[i] for i in panels],
            row_groups=[["a", "b"]] if len(panels) == 2 else [["a", "b"], ["c", "d"]],
            column_groups=[["a", "c"], ["b", "d"]] if len(panels) == 4 else None,
            json_out=Path(os.environ["XY_FIGURE_QA"]) / f"{stem}-alignment.json",
            strict=True)
    formats = {"png": {"dpi": 360}, "pdf": {"metadata": {"CreationDate": None}},
               "svg": {"metadata": {"Date": None}}}
    # Keep the main graphics vector based. The signed-field inset is a lattice image.
    if stem.startswith("fig3_"):
        formats["pdf"]["dpi"] = formats["svg"]["dpi"] = 600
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
    """A selected spin patch and schematic correlation bounds."""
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
    # Mark the shell radii in the upper margin, leaving all spin arrows visible.
    for loc, tag in [(0, r"$0$"), (m, r"$m$"), (2*m, r"$2m$")]:
        ax_a.plot([loc, loc], [1, 1.021], lw=.7, color=INK,
                  transform=ax_a.get_xaxis_transform(), clip_on=False)
        ax_a.text(loc, 1.035, tag, fontsize=8.4, color=INK, ha="center",
                  va="bottom", transform=ax_a.get_xaxis_transform())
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
    cax.annotate("Harmonic", xy=(0.5, 1.005), xytext=(1.76, 1.095),
                 xycoords="axes fraction", textcoords="axes fraction",
                 fontsize=7.3, color=GRAY, ha="center", va="bottom",
                 arrowprops=dict(arrowstyle="->", color=GRAY, lw=0.7, shrinkA=1, shrinkB=1))

    # Only growth rates are shown. Suppress numerical scales and all intercepts.
    X = np.geomspace(32.0, 3200.0, 400)  # schematic coordinate ln r
    lower, upper = X/8, X
    slow = 0.5*np.log(X)
    ax_b.fill_between(X, lower, upper, color=SOFT_TEAL, alpha=0.94)
    ax_b.fill_between(X, 0.60, lower, color="#FCEEF7", lw=0)
    ax_b.plot(X, upper, color=DARK_BLUE, lw=1.35, ls=":")
    ax_b.plot(X, lower, color=DARK_TEAL, lw=1.55)
    ax_b.plot(X, slow, color=DARK_MAGENTA, lw=1.5, ls=DASH)
    # The low-temperature hypothesis attaches only to the dotted guide.
    ax_b.annotate(r"$\ln r$  $(K\geq K_c^{\rm nn})$", xy=(158,158), xytext=(134,575),
                  color=DARK_BLUE, ha="center", va="center", fontsize=9.,
                  arrowprops=dict(arrowstyle="-", lw=.78, color=DARK_BLUE,
                                  shrinkA=3., shrinkB=2.))
    ax_b.annotate(r"$\alpha\,\ln r$", xy=(840,105), xytext=(980,32),
                  color=DARK_TEAL, ha="center", va="center",
                  arrowprops=dict(arrowstyle="-", lw=.78, color=DARK_TEAL,
                                  shrinkA=3., shrinkB=2.))
    ax_b.text(326, 115, "XY bounds", color=DARK_TEAL, ha="center",
              va="center", fontweight="bold")
    ax_b.text(329, 5.8, r"$\eta\,\ln\ln r$", color=DARK_MAGENTA, ha="center")
    ax_b.text(495, 1.03, r"Excluded as $r\to\infty$", color=DARK_MAGENTA,
              fontsize=8.15, ha="center", fontweight="bold")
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

    # Only these two axes are schematic. End the spines with open arrowheads
    # instead of adding a second set of axes or numerical ticks.
    for side in ("bottom", "left"):
        ax_b.spines[side].set_visible(False)
    for end in [(1.026, 0), (0, 1.035)]:
        ax_b.add_patch(FancyArrowPatch(
            (0, 0), end, transform=ax_b.transAxes, color=INK,
            arrowstyle="->,head_length=4.2,head_width=1.85",
            shrinkA=0, shrinkB=0, mutation_scale=1, lw=.88,
            joinstyle="round", capstyle="round", zorder=9, clip_on=False))
    save_all(fig, "fig1_mechanism")


def style_log2_axis(ax, ticks, limits):
    ax.set_xscale("log", base=2)
    ax.set_xlim(*limits)
    ax.set_xticks(ticks)
    ax.set_xticklabels([str(i) for i in ticks])
    ax.xaxis.set_minor_locator(FixedLocator([1.5 * t for t in ticks if 1.5 * t < limits[1]]))
    ax.xaxis.set_minor_formatter(NullFormatter())
    ax.yaxis.set_minor_locator(AutoMinorLocator(2))


def make_fig2(summary):
    """Finite-square shell curvature and the compact-to-Gaussian correlation ratio."""
    d64 = summary.loc[summary.L == 64]
    d128 = summary.loc[summary.L == 128]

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

    # Exact shell sum in the denominator, without any fitted scale factor.
    ax_i = ax_b.inset_axes([.136, .122, .363, .247])
    ax_i.set_facecolor("none")
    style_log2_axis(ax_i, [1, 4, 16, 31], (.85, 40))
    ax_i.set_ylim(.03, 1.)
    ax_i.set_yticks([.2, .6, 1.])
    ax_i.set_yticklabels(["0.2", "0.6", "1"])
    ax_i.tick_params(labelsize=7.2, length=2.5, pad=1.65, width=.65)
    ax_i.tick_params(which="minor", length=1.5, width=.5)
    ax_i.set_ylabel(r"$D_{128}/D_{\rm harm}$", fontsize=8.0, labelpad=1.55)
    ax_i.set_xlabel(r"$m$", fontsize=7.8, labelpad=-.8)
    for sp in ("bottom", "left"):
        ax_i.spines[sp].set_linewidth(.70)
    for K, (color, label_color, marker) in SERIES.items():
        sub = d128.loc[(d128.K == K) & d128.radius.isin([1, 2, 4, 8, 16, 31])]
        y = sub.D_ratio.values
        ax_i.errorbar(sub.radius, y,
                      yerr=[y - sub.D_ratio_lo.values, sub.D_ratio_hi.values-y],
                      color=label_color, lw=.8, marker=marker, ms=2.75, mfc=color,
                      mec=label_color, mew=.42, ecolor=INK, elinewidth=.8, capsize=1.5,
                      barsabove=True)
    save_all(fig, "fig2_torus_data")


def trial_pair(L=128, R=24):
    """Normalized peak differences with sources (-R/2,0) and (R/2,0).

    The cap at radius R changes the field, never the interaction.
    Evaluate on the entire L by L periodic lattice before displaying a window.
    """
    if L % 2 or R % 2 or R < 2 or 3*R >= L:
        raise ValueError("Use an even lattice and an even source spacing, 2 <= R < L/3.")
    u = np.arange(-L//2, L//2)
    x, y = np.meshgrid(u, u)
    def peaks(center):
        dx = (x - center + L//2) % L - L//2
        rad = np.clip(np.hypot(dx, y), 1., R)
        return (1 - np.log1p(np.log(rad)) / np.log1p(log(R)),
                1 - np.log(rad) / log(R))
    pl, pr = peaks(-R//2), peaks(R//2)
    F, A = (a - b for a,b in zip(pl, pr))
    for field in (F, A):
        np.testing.assert_allclose(field[L//2, [L//2-R//2,L//2,L//2+R//2]],
                                   [1., 0., -1.], atol=1.e-13)
        np.testing.assert_allclose(field + field[:, (-np.arange(L)) % L], 0., atol=1.e-13)
        assert np.max(np.abs(field)) <= 1. + 1.e-13
    return u, F, A


def draw_bound(bound):
    """Log-log axes in symbolic units; no value for A or alpha is assumed.

    Positions are log_M r and log_M(U/A)/alpha, with ticks labelled
    by the corresponding physical values. Only the upper bound is shown.
    """
    u=np.linspace(0,2,401)
    log_height=-np.minimum(u,1.)
    assert np.all(log_height>=-u)
    pd.DataFrame({"log_M_r":u,"log_M_bound_over_A_div_alpha":log_height,
                  "uncapped_guide":-u}).to_csv(DATA_DIR / "figure3c_bound.csv",index=False,
                                              float_format="%.13g")
    bound.set_xlim(0,2.04)
    bound.set_ylim(-2.04,.095)
    bound.fill_between(u,-2.04,log_height,color="#E6F6F5",lw=0)
    bound.plot([0,1],[0,-1],color=DARK_TEAL,linewidth=1.68,zorder=3)
    bound.plot([1,2],[-1,-1],color=DARK_VIOLET,linewidth=1.68,zorder=3)
    bound.plot([1,2],[-1,-2],ls=DASH,color=DARK_TEAL,linewidth=1.12,zorder=3)
    bound.plot([1,1],[-2.04,-1],ls=":",color=GRAY,lw=.86,zorder=2)
    bound.scatter([1],[-1],color=DARK_VIOLET,s=24,edgecolor="white",lw=.6,zorder=5)
    bound.set_xticks([0.,1.,2.])
    bound.set_xticklabels(["1",r"$M$",r"$M^2$"])
    bound.set_yticks([0.,-1.,-2.])
    bound.set_yticklabels(["1",r"$M^{-\alpha}$",r"$M^{-2\alpha}$"])
    bound.set_xlabel(r"Separation $r$")
    bound.set_ylabel(r"Correlation bound $U(r)/A$",labelpad=2)
    bound.text(.31,-.86,r"$r^{-\alpha}$",color=DARK_TEAL,ha="center",va="center",fontsize=9.3)
    bound.text(1.52,-.73,r"$M^{-\alpha}$",color=DARK_VIOLET,ha="center",va="center",fontsize=9.3)
    bound.text(1.42,-.19,r"$|C_L|\leq U(r)$",color=INK,ha="center",va="center",fontsize=9.2)


def make_fig3():
    """Nested rotations, shell sums, the capped bound and the trial radius."""
    fig=plt.figure(figsize=(178/25.4,107/25.4))
    grid=fig.add_gridspec(2,2,left=.113,right=.981,bottom=.105,top=.944,
                         wspace=.307,hspace=.52)
    ax=fig.add_subplot(grid[0,0])
    shell=fig.add_subplot(grid[0,1])
    bound=fig.add_subplot(grid[1,0])
    ax_cap=fig.add_subplot(grid[1,1])
    for k,p in enumerate((ax,shell,bound,ax_cap)):
        panel_tag(p, "("+chr(97+k)+")", x=-.26 if p in (ax,bound) else -.185, y=1.044)

    # These choices illustrate the algebra. They do not estimate constants of the model.
    B0, D = 3., 5.
    eps, b = 1/(1+B0), min(1/6,1/(1+D))
    p0 = 2*eps-B0*eps**2
    assert 0 < p0 < 1 and np.isclose(p0,5/16)
    assert 2*b-D*b**2 >= b
    ic, mc, oc = DARK_MAGENTA, DARK_VIOLET, DARK_TEAL
    ils, mls, ols = (0,(4,2)), (0,(6,1.65,1.2,1.65)), "-"
    # (a) Keep the actual relative amplitudes. All three cuts use the same pair
    # only for comparison. The proof bounds arbitrary nested source pairs.
    L,R = 128,24
    coord, fn, ln = trial_pair(L,R)
    field_f, field_l = fn*np.log1p(log(R)), ln*log(R)
    use = abs(coord) <= 36
    x = coord[use]
    v,w,a = eps*field_f[L//2,use], field_f[L//2,use], b*field_l[L//2,use]
    for profile,h in zip((v,w,a),(eps*np.log1p(log(R)),np.log1p(log(R)),b*log(R))):
        np.testing.assert_allclose(profile[x==-12]-profile[x==12],2*h,atol=1.e-12)
    pd.DataFrame({"x1":x,"v":v,"w":w,"a":a}).to_csv(
        DATA_DIR / "figure3a_shifts.csv",index=False,float_format="%.13g")
    ax.axhline(0,color="#94A2A9",lw=.65)
    for xs in (-12,12):
        ax.axvline(xs,ymin=.5 if xs<0 else .065,ymax=.935 if xs<0 else .5,
                   color="#A7B5B9",ls=":",lw=.7)
    for y,col,style,lab in [(v,ic,ils,r"Inner    $v=\varepsilon\,\Delta f_R$"),
                            (w,mc,mls,r"Middle   $w=\Delta f_R$"),
                            (a,oc,ols,r"Outer    $a=b\,\Delta\ell_R$")]:
        ax.plot(x,y,color=col,lw=1.52,ls=style,label=lab)
    ax.set_xlim(-36,36)
    ax.set_ylim(-1.72,1.72)
    ax.set_yticks([-1.5,-1,-.5,0,.5,1,1.5])
    ax.set_yticklabels(["−1.5","−1","−0.5","0","0.5","1","1.5"])
    ax.set_xticks([-36,-24,-12,0,12,24,36])
    ax.set_xlabel(r"Position $x_1$  at  $x_2=0$")
    ax.set_ylabel(r"Imaginary shift $\phi_x$")
    ax.legend(loc="upper right",fontsize=7.77,handlelength=1.86,
              handletextpad=.45,borderaxespad=.12,labelspacing=.39)
    # Inset shows w with a shared centerline through the sources.
    ins=ax.inset_axes([.055,.062,.305,.338])
    win=field_f[np.ix_(abs(coord)<=22,abs(coord)<=37)]
    cm=LinearSegmentedColormap.from_list("signed_field",["#176C77","#55C7C4",
                "#D3F2F0","#FAFBFC","#E5D5F4","#9962CC","#583199"],N=513)
    ins.imshow(win,extent=(-37.5,37.5,-22.5,22.5),cmap=cm,
               origin="lower",interpolation="nearest",vmin=-.46,vmax=.46)
    ins.contour(coord[abs(coord)<=37],coord[abs(coord)<=22],win,
                levels=[-.5,-.2,-.06,.06,.2,.5],colors=[DARK_TEAL]*3+[mc]*3,
                linewidths=.42,linestyles="-")
    ins.axhline(0,color=INK,ls=(0,(2,1.6)),lw=.68,zorder=4)
    for xx,mark in [(-12,"+"),(12,"_")]:
        ins.scatter(xx,0,s=37,color=INK,lw=.38,edgecolor="white",zorder=5)
        ins.scatter(xx,0,s=11,marker=mark,color="white",lw=.75,zorder=6)
    ins.set_xticks([])
    ins.set_yticks([])
    for sp in ins.spines.values():
        sp.set_color("#9DABB0")
        sp.set_linewidth(.54)
        sp.set_visible(True)

    # (b) The middle series gains p0 in its exponent; the outer weight has q=2.
    n=np.arange(1,4097,dtype=float)
    sums = {"n":n.astype(int)}
    for q,col,ls,lab in [(1,ic,ils,r"$q=1$"),
                         (1+p0,mc,mls,r"$q=1+p_0$"),(2,oc,ols,r"$q=2$")]:
        series=np.cumsum(n**(-q))
        sums[f"S_q{q:g}"] = series
        shell.plot(n,series,lw=1.54,ls=ls,color=col)
        shell.text(4950,series[-1],lab,color=col,fontsize=8.7,va="center")
    pd.DataFrame(sums).to_csv(DATA_DIR / "figure3b_sums.csv",index=False,float_format="%.13g")
    style_log2_axis(shell,[1,4,16,64,256,1024,4096],(.96,85000))
    shell.xaxis.set_minor_locator(FixedLocator([2 * 4**i for i in range(6)]))
    shell.set_ylim(.51,9.61)
    shell.set_yticks([1,3,5,7,9])
    shell.annotate(r"Converges for $p_0>0$", xy=(685,np.sum(n[:685]**(-1-p0))), xytext=(2250,5.18),
                   color=mc,fontsize=8.3,ha="center",va="center",
                   arrowprops=dict(arrowstyle="-",color=mc,lw=.72,shrinkB=2.7))
    shell.set_xlabel(r"Number of shells $n$")
    shell.set_ylabel(r"Partial sum $S_q(n)$")

    draw_bound(bound)
    # The cap acts on the fields and leaves all interaction bonds intact.
    curves=[]
    ratios = [(2,DARK_BLUE,DASH),(4,DARK_VIOLET,"-"),(8,DARK_MAGENTA,"-.")]
    for ratio,col,ls in ratios:
        sigma=np.linspace(1.875,2-np.log10(ratio)/31,800)
        curves.append(pd.DataFrame({"G_over_g":ratio,"sigma":sigma,"log10_M":np.log10(ratio)/(2-sigma)}))
        ax_cap.plot(sigma,np.log10(ratio)/(2-sigma),color=col,lw=1.6,ls=ls)
    ax_cap.legend(handles=[Line2D([],[],color=col,lw=1.55,ls=ls,label=rf"$G/g={ratio}$")
                           for ratio,col,ls in reversed(ratios)],loc="upper left",
                  bbox_to_anchor=(.002,.737),
                  fontsize=8.,handlelength=2.2,labelspacing=.38,handletextpad=.5,borderaxespad=.2)
    M0 = 4**8
    assert M0 == 65536
    m0 = np.log10(M0)
    ax_cap.scatter([1.875],[m0],s=30,fc=DARK_VIOLET,ec="white",lw=.8,zorder=5)
    ax_cap.set_xlim(1.868,2.002)
    ax_cap.set_ylim(0,31)
    ax_cap.set_xticks([1.875,1.90,1.925,1.95,1.975,2.])
    ax_cap.set_xticklabels(["1.875","1.900","1.925","1.950","1.975","2"])
    ax_cap.set_yticks([0,5,10,15,20,25,30])
    ax_cap.yaxis.set_minor_locator(AutoMinorLocator(2))
    ax_cap.set_xlabel(r"Tail exponent $\sigma$")
    ax_cap.set_ylabel(r"Trial radius $\log_{10} M$")
    ax_cap.axvline(2.,color=GRAY,ls=":",lw=.9)
    ax_cap.text(.045,.891,r"$\limsup_{L\to\infty}\,\langle |m_L|^2 \rangle \leq A\,M^{-\alpha}$",
                    color=INK,transform=ax_cap.transAxes,ha="left",va="center",fontsize=8.8)
    pd.concat(curves,ignore_index=True).to_csv(DATA_DIR / "figure3d_radius.csv",index=False,
                                              float_format="%.13g")
    save_all(fig,"fig3_rotations_boundary")


def render_figures(summary):
    set_prl_style()
    make_fig1()
    make_fig2(summary)
    make_fig3()


if __name__ == "__main__":
    render_figures(pd.read_csv(DATA_DIR / "torus_summary.csv"))
