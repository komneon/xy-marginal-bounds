"""Exhaust every occupied support of a four-site compact XY graph.

Eliminating the common spin angle leaves three independent periodic
quadratures. Möbius inversion of Z^2 times each bond covariance gives
the normalized mass of each exact support in the positive replica series.
"""

from fractions import Fraction
from itertools import combinations, permutations
from math import factorial, prod

import numpy as np
from scipy.special import iv


POSITIONS = (0, 1, 2, 4)
EDGES = tuple(combinations(range(len(POSITIONS)), 2))
LENGTHS = tuple(abs(POSITIONS[x] - POSITIONS[y]) for x, y in EDGES)
J = np.array([1.2 if h == 1 else 0.08 * h ** (-(2 + 15 / 8)) for h in LENGTHS])


def support_masses(points):
    angles = np.arange(points) * (2 * np.pi / points)
    grid = np.stack(np.meshgrid(angles, angles, angles, indexing="ij"), axis=-1).reshape(-1, 3)
    theta = np.column_stack((np.zeros(len(grid)), grid))
    observables = np.stack([np.cos(theta[:, x] - theta[:, y]) for x, y in EDGES], axis=1)
    cumulative = []
    for mask in range(1 << len(EDGES)):
        couplings = np.array([J[i] if mask & (1 << i) else 0 for i in range(len(J))])
        weights = np.exp(observables @ couplings)
        z = weights.mean()
        first = weights @ observables / len(weights)
        second = observables.T @ (weights[:, None] * observables) / len(weights)
        cumulative.append(z * second - np.outer(first, first))
    # The last mask uses all the couplings. Every mass has this same denominator.
    masses = np.array(cumulative) / z**2
    for bit in range(len(EDGES)):
        for mask in range(1 << len(EDGES)):
            if mask & (1 << bit):
                masses[mask] -= masses[mask ^ (1 << bit)]
    return masses


def paths(mask, start, end):
    def walk(path):
        last = path[-1]
        if last == end:
            yield path
            return
        for i, (x, y) in enumerate(EDGES):
            if mask & (1 << i) and last in (x, y):
                nxt = y if last == x else x
                if nxt not in path:
                    yield from walk(path + (nxt,))
    return list(walk((start,)))


def acceptable(path, max_span):
    beginning = path[0]
    for x, y in zip(path, path[1:]):
        if abs(POSITIONS[x] - POSITIONS[y]) > 1:
            if abs(POSITIONS[beginning] - POSITIONS[x]) > max_span:
                return False
            beginning = y
    return abs(POSITIONS[beginning] - POSITIONS[path[-1]]) <= max_span


def has_pair(mask, e, f, max_span):
    for y, yp in permutations(f):
        for first in paths(mask, e[0], y):
            for second in paths(mask, e[1], yp):
                if (set(first).isdisjoint(second) and acceptable(first, max_span)
                        and acceptable(second, max_span)):
                    return True
    return False


def check_directed_triangle():
    """On the triangle 0-1-2 plus the long arc 0->2, D=1 selects that arc."""
    K = 1.2
    long_coupling = 0.01 * 2 ** (-31 / 8)
    activity = long_coupling / 2
    grid = np.arange(53) * (2 * np.pi / 53)
    middle, end = np.meshgrid(grid, grid, indexing="ij")
    density = np.exp(K * (np.cos(middle) + np.cos(middle - end)) + long_coupling * np.cos(end))
    normalization = density.mean()
    total = np.mean(np.cos(end) * density) / normalization
    # Setting the forward arc activity to zero keeps every backward occupation.
    unmarked = np.mean(np.exp(1j * end - activity * np.exp(-1j * end)) * density) / normalization
    assert abs(unmarked.imag) < 2e-15
    indices = np.arange(-24, 25)
    current_z = np.sum(iv(abs(indices), long_coupling) * iv(abs(indices), K)**2)
    current_two_point = np.sum(iv(abs(indices), long_coupling) * iv(abs(1 - indices), K)**2)
    no_forward = sum(activity**v / factorial(v) * iv(1 + v, K)**2 for v in range(25))
    assert abs(normalization - current_z) < 2e-14
    assert abs(total - current_two_point / current_z) < 2e-14
    assert abs(unmarked.real - no_forward / current_z) < 2e-14
    covered = total - unmarked.real
    assert activity * (1 - activity) <= covered <= activity
    print(f"directed triangle, correlation {total:.9f}, covered {covered:.9f}, remainder {unmarked.real:.9f}")


def check_row_threshold():
    """Bound the infinite-lattice long-jump row using rational comparisons."""
    shell_factors = (Fraction(17, 16), Fraction(8, 7), Fraction(6, 5), Fraction(5, 4))
    upper = Fraction(0)
    for m, factor in enumerate(shell_factors, 1):
        assert factor**16 >= 2*m*m
        upper += factor * sum(
            Fraction(1, (x*x + y*y)**2)
            for x in range(-m, m + 1) for y in range(-m, m + 1)
            if max(abs(x), abs(y)) == m and x*x + y*y > 1
        )
    assert Fraction(40, 3)**4 < 2**15
    upper += Fraction(64, 15) * Fraction(3, 40)
    lower = 1 + Fraction(4, 16) + Fraction(8, 25) + Fraction(4, 64) + Fraction(4, 81)
    assert upper < Fraction(73, 30)
    assert 81*upper/200 < 1 < 121*lower/200
    assert 81 / (1 - 81*upper/200) < 5600
    print("g=0.01, exact rational row bounds confirm convergence at D=4 and divergence at D=5")


def main():
    coarse = support_masses(23)
    masses = support_masses(31)
    difference = np.max(np.abs(masses - coarse))
    assert difference < 2e-12
    assert np.min(masses) > -2e-12
    for marked in range(1 << len(EDGES)):
        indices = [m for m in range(len(masses)) if (m & marked) == marked]
        bound = 2 * prod(2*J[i] for i in range(len(J)) if marked & (1 << i))
        assert masses[indices].sum(axis=0).max() <= bound + 2e-12
    for m in range(len(masses)):
        for i, e in enumerate(EDGES):
            for j, f in enumerate(EDGES):
                if not has_pair(m, e, f, max(POSITIONS)):
                    assert abs(masses[m, i, j]) < 2e-12
    e, f = (0, 3), (2, 3)  # Both marked bonds are long and share the spin at position 4.
    i, j = EDGES.index(e), EDGES.index(f)
    all_terms = masses[:, i, j].sum()
    covered = sum(masses[m, i, j] for m in range(len(masses)) if has_pair(m, e, f, 1))
    assert 0 < covered < all_terms
    print(f"{len(masses)} supports, {len(EDGES)**2} ordered pairs, quadrature difference {difference:.3g}")
    print(f"D=1, covariance {all_terms:.9f}, covered {covered:.9f}, remainder {all_terms-covered:.9f}")
    check_directed_triangle()
    check_row_threshold()


if __name__ == "__main__":
    main()
