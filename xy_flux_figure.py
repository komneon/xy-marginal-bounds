"""Reproduce the analytic square-lattice bounds and the finite-chain benchmark."""

import argparse
from bisect import bisect_left
import csv
from fractions import Fraction
from math import exp, factorial, isqrt, sqrt
from pathlib import Path
import sys

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
from matplotlib.ticker import FixedLocator, LogFormatterMathtext, NullFormatter
import numpy as np
from scipy.special import digamma, iv


K = 6 / 5
G = 1 / 100
POWER = 31 / 8
INK = "#273542"
TEAL = "#00796F"
OCHRE = "#A15A12"
PALE = "#CAE7E2"
WARM = "#F0DDBF"


def rate(deficit):
    ratio = deficit / (8 * K)
    # Rationalize the square-root difference to avoid cancellation near zero.
    return deficit * np.arcsinh(ratio) - 8 * K * ratio**2 / (np.hypot(1, ratio) + 1)


def chain_sectors(r, cutoff=24):
    j = np.arange(-cutoff, cutoff + 1)
    chord = G * r ** (-POWER)
    chain_mode = iv(np.abs(j), K) / iv(0, K)
    shifted_mode = iv(np.abs(1 - j), K) / iv(0, K)
    chord_mode = iv(np.abs(j), chord)
    z = np.sum(chord_mode * chain_mode**r)
    w = chord_mode * shifted_mode**r / z
    return w[j <= 0].sum(), w[j >= 1].sum()


def check_spin_integrals():
    """Check conservation, the moment bound and its sign on a periodic 2x2 square."""
    edges = np.array([(0, 1), (0, 2), (1, 3), (2, 3), (0, 3), (1, 2)])
    weights = np.array([K] * 4 + [G * sqrt(2)**(-POWER)] * 2)
    # The source is 0, the sink is 3, and the single annulus has weight 1.
    field = np.array([1., 0., 0., 0.])
    drop = field[edges[:, 0]] - field[edges[:, 1]]
    outputs = []
    for points in (23, 31):
        angles = 2 * np.pi * np.arange(points) / points
        grid = np.stack(np.meshgrid(angles, angles, angles, indexing="ij"), axis=-1).reshape(-1, 3)
        theta = np.column_stack((np.zeros(len(grid)), grid))
        phase = theta[:, edges[:, 0]] - theta[:, edges[:, 1]]
        source = theta[:, 0] - theta[:, 3]
        cosine = np.cos(phase)
        sine = np.sin(phase)
        density = np.exp(cosine @ weights)
        norm = density.sum()
        correlation = density @ np.cos(source) / norm
        moments = []
        for mask in (np.arange(6) < 4, np.arange(6) >= 4):
            d = drop * mask
            observable = sine @ (weights * d)
            moment = density @ (np.sin(source) * observable) / norm
            curvature = density @ (cosine @ (weights * d**2) - observable**2) / norm
            assert curvature >= -1e-12
            for t in (-0.25, 0.25):
                generator = np.exp(cosine @ (weights * np.cosh(t * d))
                                   + 1j * (sine @ (weights * np.sinh(t * d)) - source)).sum() / norm
                assert abs(generator.imag) < 1e-12
                assert 0 <= generator.real <= exp(weights @ (np.cosh(t * d) - 1)) + 1e-12
            moments.append(moment)
        assert abs(sum(moments) - correlation) < 1e-12
        outputs.append((correlation, *moments))
    assert np.max(np.abs(np.subtract(*outputs))) < 2e-12
    return outputs[-1]


def check_square_geometry():
    """Check the finite-volume inputs to the flux bounds on odd and even tori."""
    sigma = POWER - 2
    tail_constant = (8 / sigma) * (2 * sqrt(2))**sigma
    for side in (5, 8, 13, 20):
        coordinate = np.arange(side)
        wrapped = np.minimum(coordinate, side - coordinate)
        radius = np.maximum.outer(wrapped, wrapped)
        lengths = np.hypot.outer(wrapped, wrapped)
        coupling = np.zeros_like(lengths)
        coupling[lengths == 1] = K
        coupling[lengths > 1] = G * lengths[lengths > 1]**(-POWER)
        harmonic = np.r_[0., np.cumsum(1 / np.arange(1, side + 1))]
        for R in (1, side // 2):
            a = harmonic[R] - harmonic[np.minimum(radius, R)]
            np.testing.assert_allclose(a.sum(), sum((2*m+1)**2 / (m+1) for m in range(R)))
            norm_squared = np.zeros_like(lengths)
            max_drop = np.zeros_like(lengths)
            for i, j in np.ndindex(lengths.shape):
                difference = a - np.roll(a, (i, j), axis=(0, 1))
                norm_squared[i, j] = np.sum(difference**2)
                max_drop[i, j] = np.max(np.abs(difference))
            expected = sum((8*m+4) / (m+1)**2 for m in range(R))
            np.testing.assert_allclose(norm_squared[lengths == 1].sum() / 2, expected)
            for b in (1, 2, 4, side // 2):
                assert np.max(max_drop[lengths <= b]) <= harmonic[b] + 1e-12
                energy = (coupling * norm_squared)[lengths <= b].sum() / 2
                assert energy <= 8 * harmonic[R] * (K + 64 * G * b**(2-sigma)) + 1e-12
                if b >= 2:
                    assert coupling[lengths > b].sum() <= tail_constant * G / b**sigma + 1e-12


def certify_spin_error():
    """Prove the finite r = 10,000 numerical bound by rational upper enclosures."""
    def inverse_power_upper(n, p, q):
        grid = 10**12
        n_power = n**p
        upper = bisect_left(range(grid + 1), grid**q, key=lambda u: u**q * n_power)
        return Fraction(upper, grid)

    R = 100
    b, B = 26, 252
    g = Fraction(1, 100)
    harmonic = sum(Fraction(1, i) for i in range(1, R + 1))
    assert b <= harmonic**2 < b + 1 and (B-1)**5 < R**6 <= B**5
    square_energy = 8 * harmonic - 4 * sum(Fraction(1, i*i) for i in range(1, R + 1))
    weights = {}
    for x in range(-b, b + 1):
        for y in range(-b, b + 1):
            n = x*x + y*y
            if 1 < n <= b*b:
                weights[n] = weights.get(n, 0) + (abs(x) + abs(y))**2
    moment = Fraction(6, 5) + g/4 * sum(
        weight * inverse_power_upper(n, 31, 16) for n, weight in weights.items())
    tail = 2 * Fraction(192, 5) * g * R * (R+1) * inverse_power_upper(B, 15, 8) / harmonic
    room = Fraction(97, 100) - tail
    assert room > 0 and moment * square_energy < 2 * (harmonic * room)**2


def data_tables():
    sizes = np.unique(np.rint(np.geomspace(8, 512, 90)).astype(int))
    r = np.unique(np.rint(np.geomspace(2, 10**6, 220)).astype(int))
    distance = np.arange(2, 49)
    harmonic = digamma(r + 1) + np.euler_gamma
    bounds = np.stack([(67 / 25) / sizes**2, (6000 / 167) / sizes**2])
    flux = np.stack([np.exp(-harmonic * rate(1 - alpha)) for alpha in (0.5, 0.)])
    chain = np.array([chain_sectors(int(n)) for n in distance]).T
    shorter = np.array([chain_sectors(int(n), 18) for n in distance]).T
    np.testing.assert_allclose(chain, shorter, rtol=2e-14, atol=0)
    assert distance[np.flatnonzero(chain[1] >= chain[0])[0]] == 28
    activity = G * 2**(-POWER) / 2
    assert 2 * exp(activity**2 + activity) * activity**25 / factorial(25) < 1e-100
    # Independent angular integral on the three-site chain plus chord.
    grid = np.arange(47) * (2 * np.pi / 47)
    middle, end = np.meshgrid(grid, grid, indexing="ij")
    w = np.exp(K * (np.cos(middle) + np.cos(middle - end)) + 2 * activity * np.cos(end))
    assert abs(w.ravel() @ np.cos(end).ravel() / w.sum() - chain[:, 0].sum()) < 1e-13
    return sizes, bounds, r, flux, distance, chain


def bond_windows():
    separation = np.unique(np.rint(np.geomspace(100, 10**7, 260)).astype(int))
    radii = [isqrt(int(r)) for r in separation]
    h_squared = (digamma(np.array(radii) + 1) + np.euler_gamma)**2
    assert np.min(np.abs(h_squared - np.rint(h_squared))) > 1e-9
    lower = np.floor(h_squared).astype(int)
    upper = np.array([1 + bisect_left(range(1, R*R + 1), R**6, key=lambda h: h**5) for R in radii])
    assert np.all(lower < upper)
    assert np.all(2 * (radii + upper) < separation)
    for R, B in zip(radii, upper.tolist()):
        assert (B-1)**5 < R**6 <= B**5
    return separation, lower, upper


def write_source_data(path, sizes, bounds, r, flux, distance, chain, window):
    with path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["panel", "geometry", "quantity", "abscissa", "value"])
        for label, geometry, x, series, names in (
            ("a", "square_torus", sizes, bounds, ("lower_bound", "upper_bound")),
            ("b", "square_torus", r, flux, ("upper_LR_flux_le_half", "upper_LR_flux_le_zero")),
            ("c", "square_torus", window[0], (window[1], window[2], window[0]),
             ("lower_cutoff_exclusive", "upper_cutoff_inclusive", "separation_reference")),
            ("d", "chain_plus_chord", distance, chain, ("mass_net_chord_le_zero", "mass_net_chord_ge_one")),
        ):
            for name, y in zip(names, series):
                writer.writerows((label, geometry, name, int(xx), f"{yy:.17g}") for xx, yy in zip(x, y))


def plot_figure(output, audit_tools=None):
    sizes, bounds, r, flux, distance, chain = data_tables()
    window = bond_windows()
    check_square_geometry()
    certify_spin_error()
    correlation, nn_moment, long_moment = check_spin_integrals()
    output.mkdir(exist_ok=True, parents=True)
    write_source_data(output / "source_data.csv", sizes, bounds, r, flux, distance, chain, window)
    mpl.rcParams.update({
        "font.family": "sans-serif", "font.sans-serif": ["Arial", "DejaVu Sans"],
        "font.size": 8, "axes.titlesize": 9, "axes.labelsize": 8,
        "xtick.labelsize": 7.4, "ytick.labelsize": 7.4, "legend.fontsize": 7.4,
        "text.color": INK, "axes.labelcolor": INK, "axes.edgecolor": INK,
        "xtick.color": INK, "ytick.color": INK, "axes.linewidth": .65,
        "axes.spines.right": False, "axes.spines.top": False,
        "xtick.direction": "out", "ytick.direction": "out",
        "xtick.major.size": 2.8, "ytick.major.size": 2.8,
        "xtick.major.width": .65, "ytick.major.width": .65,
        "legend.frameon": False, "mathtext.fontset": "dejavusans",
        "pdf.fonttype": 42, "ps.fonttype": 42, "svg.fonttype": "none",
        "savefig.facecolor": "white",
    })
    fig, grid = plt.subplots(2, 2, figsize=(180 / 25.4, 126 / 25.4))
    fig.subplots_adjust(left=.101, right=.98, bottom=.121, top=.923, wspace=.35, hspace=.72)
    axes = grid.flat
    for ax, letter, title in zip(axes, "abcd", ("Short-run path bounds", "Annular flux bound",
                                                  "Bond lengths near each endpoint", "Chain with one long bond")):
        ax.text(-.125, 1.15, letter, transform=ax.transAxes, fontsize=10, fontweight="bold",
                ha="left", va="center")
        ax.set_title(title, loc="left", fontweight="semibold", pad=10)
        ax.tick_params(which="minor", length=1.5, width=.45)
    a, b, c, d = grid.ravel()
    a.fill_between(sizes, bounds[0], bounds[1], color=PALE, linewidth=0)
    for boundary in bounds:
        a.plot(sizes, boundary, color=TEAL, lw=1.05)
    a.set(xscale="log", yscale="log", xlim=(8, 512), ylim=(5e-6, 1),
          xlabel="Torus side $L$", ylabel="Path weight $Q_L-H_L$")
    a.set_xticks([8, 32, 128, 512], ["8", "32", "128", "512"])
    a.yaxis.set_major_locator(FixedLocator([1e-5, 1e-3, 1e-1, 1]))
    a.yaxis.set_major_formatter(LogFormatterMathtext())
    a.xaxis.set_minor_formatter(NullFormatter())
    b.plot(r, flux[0], color=TEAL, lw=1.65, label=r"$W_{>1}/s_r\leq 1/2$")
    b.plot(r, flux[1], color=INK, lw=1.4, ls=(0, (4, 2)), label=r"$W_{>1}/s_r\leq 0$")
    b.set(xscale="log", xlim=(2, 1e6), ylim=(.4, 1.015),
          xlabel="Separation $r$ (lattice units)", ylabel="Upper bound on source weight")
    b.set_xticks([10, 1e3, 1e5])
    b.xaxis.set_major_formatter(LogFormatterMathtext())
    b.set_yticks([.4, .6, .8, 1.0], ["0.4", "0.6", "0.8", "1.0"])
    b.legend(loc="lower left", borderpad=.25, labelspacing=.42, handlelength=1.75, handletextpad=.5)
    separation, lower, upper = window
    c.fill_between(separation, lower, upper, color=WARM, linewidth=0)
    for limit in (lower, upper):
        c.plot(separation, limit, color=OCHRE, lw=1.05)
    ref, = c.plot(separation, separation, color=INK, lw=1.15, ls=(0, (2.5, 2)),
                  label="Endpoint separation")
    c.set(xscale="log", yscale="log", xlim=(100, 1e7), ylim=(4, 2e7),
          xlabel="Separation $r$ (lattice units)", ylabel="Bond length $h$ (lattice units)")
    c.set_xticks([1e2, 1e4, 1e6])
    c.yaxis.set_major_locator(FixedLocator([10, 1e3, 1e5, 1e7]))
    c.yaxis.set_major_formatter(LogFormatterMathtext())
    c.legend(handles=[ref, Patch(facecolor=WARM, edgecolor=OCHRE, linewidth=.75, label="Local bond window")],
             loc="upper left", borderpad=.25, handlelength=1.7, handletextpad=.5)
    d.plot(distance, chain[0], color=INK, lw=1.5, ls=(0, (4, 2)), label=r"Net chord flux $\leq 0$")
    d.plot(distance, chain[1], color=OCHRE, lw=1.75, label=r"Net chord flux $\geq 1$")
    d.set(yscale="log", xlim=(2, 48), ylim=(4e-15, 1),
          xlabel="Chain length $r$ (bonds)", ylabel="Contribution to $C(r)$")
    d.set_xticks([2, 16, 28, 48])
    d.yaxis.set_major_locator(FixedLocator([1e-14, 1e-10, 1e-6, 1e-2, 1]))
    d.yaxis.set_major_formatter(LogFormatterMathtext())
    d.legend(loc="upper right", borderpad=.25, handlelength=1.4, handletextpad=.45, labelspacing=.42)
    fig.canvas.draw()
    geometry = np.array([ax.get_position().bounds for ax in grid.ravel()])
    assert np.max(np.ptp(geometry[:, 2:], axis=0)) < 1e-9
    if audit_tools:
        sys.path.insert(0, str(audit_tools))
        from audit_panel_alignment import require_matplotlib_panel_alignment
        qa = output / "qa"
        qa.mkdir(exist_ok=True)
        require_matplotlib_panel_alignment(fig, json_out=qa / "alignment.json",
                                           strict=True, require_panel_labels=True)
    fig.savefig(output / "xy_flux.pdf")
    fig.savefig(output / "xy_flux.svg")
    fig.savefig(output / "xy_flux.png", dpi=320)
    fig.savefig(output / "xy_flux.tiff", dpi=600, pil_kwargs={"compression": "tiff_lzw"})
    plt.close(fig)
    print(f"2x2 torus: C={correlation:.9f}, short moment={nn_moment:.9f}, long moment={long_moment:.9f}")
    print("Chain sector crossover between 27 and 28 bonds.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).parent / "figures" / "xy_flux")
    parser.add_argument("--audit-tools", type=Path, help="Optional directory containing the panel-alignment auditor.")
    opts = parser.parse_args()
    plot_figure(opts.output, opts.audit_tools)
