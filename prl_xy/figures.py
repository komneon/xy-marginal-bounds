"""Build the two main figures and export the certified square-lattice data."""
import argparse
from pathlib import Path
import re
import sys

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.path import Path as DrawPath
from matplotlib.patches import FancyArrowPatch, PathPatch, Rectangle
import numpy as np

from bounds import check_integrals, check_square_geometry, source_rows, write_table


INK = "#293947"
GREEN = "#006E68"
GOLD = "#A45C16"
GRID = "#BBC7CB"
PALE = "#EDF4F3"
width_mm = 178


def style():
    mpl.rcParams.update({
        "font.family": "sans-serif", "font.sans-serif": ["Arial", "DejaVu Sans"],
        "font.size": 8.5, "axes.labelsize": 8.5, "axes.titlesize": 9,
        "xtick.labelsize": 8, "ytick.labelsize": 8, "legend.fontsize": 8,
        "axes.edgecolor": INK, "axes.labelcolor": INK, "text.color": INK,
        "xtick.color": INK, "ytick.color": INK, "axes.linewidth": .7,
        "xtick.major.width": .7, "ytick.major.width": .7,
        "axes.spines.top": False, "axes.spines.right": False,
        "mathtext.fontset": "dejavusans", "legend.frameon": False,
        "pdf.fonttype": 42, "ps.fonttype": 42, "svg.fonttype": "none",
        "svg.hashsalt": "xy-ward", "savefig.facecolor": "white",
    })


def title(ax, label, name, *, diagram=False):
    y = 1.075 if diagram else 1.09
    ax.text(0, y, label, transform=ax.transAxes, weight="bold", va="baseline", fontsize=9.2)
    ax.text(.14, y, name, transform=ax.transAxes, weight="semibold", va="baseline", fontsize=9)


def arrow(ax, p, q, color, width=1, head=5):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", color=color, lw=width,
                                 mutation_scale=head, shrinkA=0, shrinkB=0))


def concept():
    fig, axes = plt.subplots(1, 3, figsize=(width_mm/25.4, 61/25.4))
    fig.subplots_adjust(left=.025, right=.983, bottom=.11, top=.83, wspace=.22)
    for ax in axes:
        ax.set(xlim=(0,1), ylim=(0,1))
        ax.axis("off")
    a, b, c = axes
    title(a, "a", "Weak long-range exchange", diagram=True)
    title(b, "b", "Two possible limits", diagram=True)
    title(c, "c", "Endpoint probes", diagram=True)

    xs = np.linspace(.1, .90, 6)
    ys = np.linspace(.20, .72, 4)
    for x in xs:
        a.plot([x,x], [ys[0],ys[-1]], color=GRID, lw=.65, zorder=0)
    for y in ys:
        a.plot([xs[0],xs[-1]], [y,y], color=GRID, lw=.65, zorder=0)
    for i,x in enumerate(xs):
        for j,y in enumerate(ys):
            theta = .84*i + .62*j + .36*np.sin(i-j)
            arrow(a, (x,y), (x+.069*np.cos(theta), y+.08*np.sin(theta)), GREEN, .95, 4.2)
    p, q = (xs[1], ys[2]), (xs[-1], ys[-1])
    a.add_patch(PathPatch(DrawPath([p,(.20,1.05),(.83,1.09),q],
                                   [DrawPath.MOVETO]+[DrawPath.CURVE4]*3),
                          fill=False, lw=1.4, color=GOLD))
    a.scatter(*zip(p,q), s=12, facecolor=GOLD, edgecolor="white", linewidth=.4, zorder=4)
    a.plot(xs[1:3], [ys[0],ys[0]], lw=2.1, color=INK, solid_capstyle="round")
    a.plot([.02,.13], [.067,.067], color=INK, lw=2.0)
    a.text(.16,.067,"Nearest K",va="center",fontsize=8)
    a.plot([.55,.66], [.067,.067], color=GOLD, lw=1.6)
    a.text(.69,.067,r"$g\,h^{-31/8}$",va="center",fontsize=8.5)

    arrow(b, (.15,.16), (.96,.16), INK, .75, 4.2)
    arrow(b, (.15,.16), (.15,.96), INK, .75, 4.2)
    b.text(.55,.025,"log distance",ha="center",va="center",fontsize=8)
    b.text(.015,.56,"log correlation",ha="center",va="center",rotation=90,rotation_mode="anchor",fontsize=8)
    u = np.linspace(0,1,120)
    x = .19+.71*u
    b.plot(x,.86-.26*(1-np.exp(-2.1*u)),color=GOLD,lw=1.7)
    b.plot(x,.86-.59*u,color=GREEN,lw=1.45,ls=(0,(4,2.2)))
    b.text(.66,.795,"Plateau",color=GOLD,fontsize=8,ha="center")
    b.text(.45,.32,"Algebraic",color=GREEN,fontsize=8,ha="center")

    # Each sampled bond has one end in the active squares and both ends inside
    # the corresponding larger box. No line connects the two boxes.
    c.text(.505,.895,r"Retained bonds  $b<h\leq B$",ha="center",fontsize=8)
    for center, label in ((.24,"x"),(.77,"y")):
        y = .58
        c.add_patch(Rectangle((center-.19,y-.216),.38,.432,
                              facecolor=PALE,edgecolor="#869DA0",lw=.65,linestyle=(0,(3,2))))
        for rad in (.067,.125):
            c.add_patch(Rectangle((center-rad,y-rad*1.14),2*rad,2.28*rad,
                                  facecolor="none",edgecolor="#87AAA8",lw=.65))
        for shift in (-1,1):
            u0 = (center+shift*.035,y+shift*.021)
            v0 = (center+shift*.145,y-shift*.125)
            c.plot([u0[0],v0[0]],[u0[1],v0[1]],color=GOLD,lw=1.35)
            c.scatter(*zip(u0,v0),s=6,color=GOLD,linewidth=0,zorder=3)
        c.scatter([center],[y],s=13,color=INK,linewidth=0,zorder=4)
        c.text(center,.257,label,weight="bold",ha="center",fontsize=8)
    c.annotate("",(.77,.172),(.24,.172),
               arrowprops={"arrowstyle":"<->","lw":.7,"color":INK,"mutation_scale":6})
    c.text(.505,.063,"Separation r",ha="center",fontsize=8)
    return fig


def result(rows):
    fig, (a,b) = plt.subplots(1, 2, figsize=(width_mm/25.4, 72/25.4))
    fig.subplots_adjust(left=.097,right=.979,bottom=.24,top=.82,wspace=.40)
    title(a,"a","Two-point reconstruction")
    title(b,"b","Magnetization reconstruction")
    x = np.array([float(q["log10_r"]) for q in rows])
    def y(field):
        return np.array([float(q[field]) for q in rows])
    lin, quad = y("linear_error_upper"), y("two_end_error_upper")
    a.plot(x,lin,color=INK,lw=1.25,ls=(0,(4,2.3)),label="Endpoint average")
    a.plot(x,quad,color=GREEN,lw=1.75,label="Bilinear correction")
    ix = np.flatnonzero(quad < lin)[0]
    a.scatter([x[ix]],[quad[ix]],s=20,facecolor="white",edgecolor=GREEN,linewidth=1.1,zorder=4)
    a.set(xlabel=r"Log separation $\log_{10} r$",ylabel="Absolute error bound")
    b.plot(x,y("magnetization_mismatch_upper"),color=GREEN,lw=1.75,label=r"Weak tail  $g=0.01$")
    b.plot(x,y("zero_tail_mismatch_upper"),color=INK,lw=1.25,ls=(0,(4,2.3)),label=r"Nearest neighbours  $g=0$")
    b.set(xlabel=r"Log system size $\log_{10} L$",ylabel="Mean-square mismatch bound")
    for ax in (a,b):
        ax.set(xlim=(0,86),ylim=(.078,3.05),yscale="log")
        ax.set_xticks([0,20,40,60,80])
        ax.set_yticks([.1,.25,.5,1,2],["0.1","0.25","0.5","1","2"])
        ax.tick_params(which="minor",length=0)
        ax.legend(loc="upper right",handlelength=1.7,borderpad=.15,labelspacing=.5)
    return fig


def export(fig, dest, audit_tools):
    fig.canvas.draw()
    if audit_tools:
        sys.path.insert(0, str(audit_tools))
        from audit_panel_alignment import require_matplotlib_panel_alignment
        require_matplotlib_panel_alignment(fig, json_out=dest.parent/"qa"/(dest.name+"-alignment.json"),
                                           strict=True, require_panel_labels=True)
    fig.savefig(dest.with_suffix(".pdf"))
    fig.savefig(dest.with_suffix(".svg"))
    # The viewBox is measured in points. Express text sizes in those same SVG
    # user units so layout software reads them at their intended physical size.
    svg = dest.with_suffix(".svg")
    markup = re.sub(r'<!DOCTYPE svg PUBLIC.*?>', '', svg.read_text(encoding="utf-8"), count=1, flags=re.DOTALL)
    def font_units(match):
        tag = match.group(0)
        size = re.search(r'font-size:\s*([\d.]+)px;\s*', tag)
        if not size:
            return tag
        return tag.replace(size.group(0), "", 1)[:-1] + f' font-size="{size.group(1)}">'
    svg.write_text(re.sub(r'<(?:text|tspan)\b[^>]*>', font_units, markup), encoding="utf-8")
    fig.savefig(dest.with_suffix(".png"),dpi=320)
    fig.savefig(dest.with_suffix(".tiff"),dpi=600,pil_kwargs={"compression":"tiff_lzw"})
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).parent/"figures")
    parser.add_argument("--audit-tools", type=Path)
    args = parser.parse_args()
    (args.output/"qa").mkdir(exist_ok=True, parents=True)
    style()
    check_square_geometry()
    rows = source_rows()
    print("Four-site angular quadrature:", check_integrals())
    write_table(rows, args.output/"bounds.csv")
    export(concept(),args.output/"fig1_concept",args.audit_tools)
    export(result(rows),args.output/"fig2_result",args.audit_tools)
