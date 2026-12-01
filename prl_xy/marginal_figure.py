"""Draw the marginal XY figures from independent compact replicas and exact Gaussian sums."""
import argparse
import csv
from math import log, pi
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Arc, FancyArrowPatch, Rectangle
from matplotlib.ticker import AutoMinorLocator, FixedLocator, NullFormatter
import numpy as np
import pandas as pd
from scipy.stats import t as student_t

from figures import export
from marginal_observables import gaussian_correlation, check_geometry


INK = "#202126"
GRAY = "#61636B"
TEAL = "#00B6BD"
VIOLET = "#8348C7"
MAGENTA = "#C000B4"
# Curve colour, darker label colour and a redundant symbol for monochrome print.
SERIES = {1.: (MAGENTA, "#A00096", "o"), 1.2: (VIOLET, "#703AAE", "s"),
          1.5: ("#378AC4", "#226B9D", "^"), 2.: (TEAL, "#007C81", "D")}
DASH = (0, (4, 2.4))
PLOT_RADII = (1, 2, 3, 4, 6, 8, 12, 16, 22, 31)


def harmonic_shell(radius):
    """Exact perimeter sum of squared projected bond lengths for unit curvature."""
    if radius < 1:
        raise ValueError("A shell must have positive inner radius.")
    weight = 0.
    for n in range(radius+1, 2*radius+1):
        j = np.arange(1, n+1, dtype=float)
        weight += 2/n**2 + 8*np.sum(1/(n**2 + j*j))
    return weight/(4*log(2))


def check_direct(radius, reference):
    grid = np.arange(-2*radius, 2*radius+1)
    x, y = np.meshgrid(grid, grid, indexing="ij")
    shell = np.maximum(abs(x), abs(y)) > radius
    h2 = x[shell].astype(float)**2 + y[shell].astype(float)**2
    np.testing.assert_allclose((x[shell]**2/h2**2).sum()/(2*log(2)), reference, rtol=2e-14)


def publication_style():
    mpl.rcParams.update({
        "font.family": "sans-serif", "font.sans-serif": ["Arial", "DejaVu Sans"],
        "font.size": 8.5, "axes.labelsize": 9, "xtick.labelsize": 8, "ytick.labelsize": 8,
        "text.color": INK, "axes.labelcolor": INK, "axes.edgecolor": INK,
        "xtick.color": INK, "ytick.color": INK, "axes.linewidth": .8,
        "axes.spines.top": False, "axes.spines.right": False, "legend.frameon": False,
        "xtick.direction": "in", "ytick.direction": "in", "xtick.major.size": 3.7,
        "ytick.major.size": 3.7, "xtick.minor.size": 2.1, "ytick.minor.size": 2.1,
        "xtick.major.width": .72, "ytick.major.width": .72, "axes.labelpad": 4,
        "mathtext.fontset": "dejavusans", "pdf.fonttype": 42, "ps.fonttype": 42,
        "svg.fonttype": "none", "svg.hashsalt": "marginal-xy", "savefig.facecolor": "white",
    })


def panel(ax, letter, heading, y=1.095):
    ax.text(-.015, y, letter, transform=ax.transAxes, fontsize=12, fontweight="bold",
            ha="left", va="baseline", clip_on=False)
    ax.text(.090, y, heading, transform=ax.transAxes, fontsize=9.5, fontweight="bold",
            ha="left", va="baseline", clip_on=False)


def spin(ax, start, end, color):
    ax.add_patch(FancyArrowPatch(start, end, arrowstyle="-|>", mutation_scale=9.5,
                                lw=1.6, color="white", shrinkA=0, shrinkB=0, zorder=5))
    ax.add_patch(FancyArrowPatch(start, end, arrowstyle="-|>", mutation_scale=8,
                                lw=1.15, color=color, shrinkA=0, shrinkB=0, zorder=6))


def concept():
    fig, (a, b) = plt.subplots(1, 2, figsize=(178/25.4, 66/25.4))
    fig.subplots_adjust(left=.073, right=.978, bottom=.213, top=.805, wspace=.36)
    panel(a, "a", "Bonds in a distance shell")
    panel(b, "b", "Curvature of a single bond")
    a.set(ylim=(-4.8, 4.8), aspect="equal", adjustable="datalim")
    a.set_axis_off()
    for width, fill, edge in ((9, "#DDF6F5", "#6CC8C8"), (5, "white", "#6CC8C8")):
        a.add_patch(Rectangle((-width/2, -width/2), width, width, facecolor=fill, ec=edge, lw=.55))
    xy = np.arange(-5, 6)
    x, y = np.meshgrid(xy, xy)
    d = np.maximum(abs(x), abs(y))
    for mask, color, area in ((d > 4, "#CFD2D5", 3.), (d < 3, "#BDC1C5", 4.3),
                              ((d > 2) & (d <= 4), "#049EA4", 6.1)):
        a.scatter(x[mask], y[mask], s=area, c=color, lw=0, zorder=2)
    # Both endpoints lie at lattice sites. The annulus boundaries enclose the participating cells.
    a.plot([0, 3], [0, 2], color=INK, lw=1.1, zorder=3)
    a.plot([0, 3, 3], [0, 0, 2], color=GRAY, lw=.67, ls=(0, (2, 1.7)), zorder=3)
    a.scatter([0, 3], [0, 2], s=15, facecolor=INK, edgecolor="white", lw=.45, zorder=4)
    spin(a, (0, 0), (-.56, 1.70), VIOLET)
    spin(a, (3, 2), (4.48, 2.79), MAGENTA)
    a.plot([3, 2.58], [2, 3.27], lw=.65, ls=(0, (2, 1.4)), color=VIOLET, zorder=3)
    a.add_patch(Arc((3, 2), 1.55, 1.55, theta1=28, theta2=108, lw=.7, color=INK, zorder=4))
    a.text(3.43, 3.15, r"$\phi$", ha="left", va="bottom", fontsize=8)
    a.text(-.40, -.40, r"$0$", ha="right", va="top", fontsize=8)
    a.text(3.24, 1.85, r"$z$", ha="left", va="top", fontsize=8)
    a.text(1.55, -.46, r"$z_1$", ha="center", va="top", fontsize=8)
    a.text(.50, -.206, r"$m<\|z\|_\infty\leq 2m$", ha="center", va="baseline",
           fontsize=9, transform=a.transAxes)

    phi = np.linspace(-pi, pi, 401)
    b.axhline(0, color="#CCCDD1", lw=.6, zorder=0)
    b.plot(phi, np.ones_like(phi), color=GRAY, lw=1, ls=DASH)
    b.plot(phi, np.cos(phi), color=VIOLET, lw=1.8)
    b.text(-2.91, 1.105, "Harmonic", fontsize=8, color=GRAY)
    b.annotate("Compact XY", xy=(2.23, np.cos(2.23)), xytext=(.21, -.63),
               ha="center", va="center", fontsize=8, color="#703AAE",
               arrowprops=dict(arrowstyle="-", color="#703AAE", lw=.65, shrinkB=2))
    b.set(xlim=(-pi, pi), ylim=(-1.13, 1.38), xlabel=r"Angle difference $\phi=\theta_0-\theta_z$",
          ylabel=r"Bond curvature $V''(\phi)$")
    b.set_xticks([-pi, -pi/2, 0, pi/2, pi],
                 [r"$-\pi$", r"$-\pi/2$", "0", r"$\pi/2$", r"$\pi$"])
    b.set_yticks([-1, 0, 1])
    b.xaxis.set_minor_locator(AutoMinorLocator(2))
    b.yaxis.set_minor_locator(AutoMinorLocator(4))
    return fig


def reduce_replicas(path):
    raw = pd.read_csv(path)
    data = raw.loc[(raw.L == 128) & (raw.g == .01)]
    if set(data.K) != set(SERIES):
        raise ValueError("Missing couplings for the L=128 comparison.")
    chains = data[["K", "replica", "seed", "initial", "warmup_clusters", "samples", "cluster_stride"]].drop_duplicates()
    if (len(chains) != 48 or chains.seed.nunique() != len(chains)
            or not chains.groupby(["K", "initial"]).size().eq(6).all()
            or set(chains.initial) != {"random", "aligned"}
            or set(chains.warmup_clusters) != {24000} or set(chains.samples) != {1536}
            or set(chains.cluster_stride) != {4}):
        raise ValueError("Production chain metadata are inconsistent with the figure.")
    if set(data.radius) != set(range(1,32)) or set(data.half) != {0, 1}:
        raise ValueError("The expected distance shells or time blocks are missing.")
    group_keys = ["K", "radius", "replica"]
    blocks = data.groupby(group_keys)
    if not (blocks.size().eq(2).all() and blocks.half.nunique().eq(2).all()
            and blocks.seed.nunique().eq(1).all()):
        raise ValueError("Every replica must have both time blocks.")
    means = blocks[["C_axis", "D_shell"]].mean()
    output = []
    for K, group in means.groupby(level="K"):
        gaussian = gaussian_correlation(128, K, .01)
        for radius, rep in group.groupby(level="radius"):
            n = len(rep)
            if n != 12:
                raise ValueError("The production figure requires all 12 independent replicas.")
            c, d = rep.mean()
            c_err, d_err = student_t.ppf(.975, n-1) * rep.sem()
            cg = gaussian[radius, 0]
            datum = dict(L=128, K=K, g=.01, radius=radius, replicas=n,
                         C=c, C_lo=c-c_err, C_hi=c+c_err, D=d, D_lo=d-d_err, D_hi=d+d_err,
                         D_harmonic=harmonic_shell(radius), C_harmonic=cg)
            if radius > 1:
                if not 0 < c-c_err < c+c_err < 1:
                    raise ValueError("Cannot transform this finite-volume correlation interval.")
                s, lo, hi, sg = -np.log([c, c+c_err, c-c_err, cg])/log(radius)
                datum.update(s=s, s_lo=lo, s_hi=hi, s_harmonic=sg)
            output.append(datum)
    return pd.DataFrame(output)


def radius_axis(ax, ticks, limits):
    ax.set_xscale("log", base=2)
    ax.set_xlim(*limits)
    ax.set_xticks(ticks, [str(i) for i in ticks])
    ax.xaxis.set_minor_locator(FixedLocator([1.5*t for t in ticks if 1.5*t < limits[1]]))
    ax.xaxis.set_minor_formatter(NullFormatter())
    ax.yaxis.set_minor_locator(AutoMinorLocator(2))


def measured(ax, d, variable, color, marker):
    y = d[variable]
    ax.plot(d.radius, y, lw=.95, color=color, zorder=2)
    ax.errorbar(d.radius, y, yerr=[y-d[variable+"_lo"], d[variable+"_hi"]-y],
                ls="none", marker=marker, ms=3.7, mfc=color, mec=INK, mew=.38,
                ecolor=INK, elinewidth=.68, capsize=1.8, zorder=4)


def result(data):
    fig, (a, b) = plt.subplots(1, 2, figsize=(178/25.4, 82/25.4))
    fig.subplots_adjust(left=.082, right=.977, bottom=.171, top=.746, wspace=.31)
    panel(a, "a", "Long-bond curvature", 1.29)
    panel(b, "b", "Axial spin correlations", 1.29)
    a.text(0, 1.115, r"$D_{\rm XY}=O(m^{-\alpha})$,     $D_{\rm harm}\to\pi/2$",
           transform=a.transAxes, fontsize=8.5)
    b.text(0, 1.115, r"$\liminf\,s_{\rm XY}\geq\alpha>0$,     $s_{\rm harm}\to0$",
           transform=b.transAxes, fontsize=8.5)
    radius_axis(a, [1, 2, 4, 8, 16, 32], (.87, 50))
    radius_axis(b, [2, 4, 8, 16, 32], (1.84, 35.0))
    a.set(ylim=(0., 1.68), yticks=[0, .4, .8, 1.2, 1.6],
          xlabel=r"Inner shell radius $m$", ylabel=r"Shell curvature $D_L(m)$")
    b.set(ylim=(.07, .97), yticks=[.1, .3, .5, .7, .9],
          xlabel=r"Spin separation $r$", ylabel=r"$-\ln C_L(r)\,/\,\ln r$")
    harm = data.loc[data.K == 1.]
    a.plot(harm.radius, harm.D_harmonic, ls=DASH, lw=1.15, color=INK)
    a.text(2.1, 1.47, "Harmonic", color=INK, fontsize=8)
    for K, (color, label_color, marker) in SERIES.items():
        all_r = data.loc[data.K == K]
        kept = all_r.loc[all_r.radius.isin(PLOT_RADII)]
        measured(a, kept, "D", color, marker)
        a.annotate(f"{K:.1f}", (32, kept.D.iloc[-1]), xytext=(2, 0), textcoords="offset points",
                   ha="left", va="center", color=label_color, fontsize=8, fontweight="bold")
        positive = all_r.loc[all_r.radius > 1]
        b.plot(positive.radius, positive.s_harmonic, color=color, lw=.92, ls=DASH, zorder=1)
        measured(b, kept.loc[kept.radius > 1], "s", color, marker)
    a.text(38, 1.117, r"$K$", color=INK, ha="center", fontsize=8)
    b.legend(handles=[Line2D([], [], color=INK, marker="o", ms=3.6, lw=.95, label="Compact XY"),
                      Line2D([], [], color=INK, lw=1.05, ls=DASH, label="Harmonic")],
             loc="upper right", fontsize=8, borderaxespad=.25, labelspacing=.36,
             handlelength=2.05, handletextpad=.55)
    return fig


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, default=Path(__file__).parent/"figures")
    p.add_argument("--replicas", type=Path)
    p.add_argument("--audit-tools", type=Path)
    args = p.parse_args()
    (args.output/"qa").mkdir(parents=True, exist_ok=True)
    check_geometry()
    with (args.output/"marginal_shell.csv").open("w", encoding="utf-8", newline="") as file:
        writer = csv.writer(file)
        writer.writerow(["inner_radius_m","outer_radius_2m","harmonic_shell_per_g_per_log_length"])
        for m in (2**j for j in range(12)):
            d = harmonic_shell(m)
            if m <= 32:
                check_direct(m, d)
            if abs(d-pi/2) > (pi+2)/(4*m*log(2)):
                raise ArithmeticError("Harmonic lattice sum exceeds its discretization bound.")
            writer.writerow([m, 2*m, f"{d:.15g}"])
    data = reduce_replicas(args.replicas or args.output/"marginal_replicas.csv")
    data.to_csv(args.output/"marginal_observables.csv", index=False, float_format="%.12g")
    publication_style()
    export(concept(), args.output/"fig_marginal_concept", args.audit_tools)
    export(result(data), args.output/"fig_marginal_shell", args.audit_tools)


if __name__ == "__main__":
    main()
