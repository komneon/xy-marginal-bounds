"""Finite-square bounds for the two-endpoint Ward reconstruction.

All exported error ceilings use outward rational arithmetic. The second check uses
an independent periodic-angle quadrature on the four-site square.
"""
import csv
from fractions import Fraction as F
from functools import cache
from math import isqrt, log10
from pathlib import Path

import numpy as np

K = F(6, 5)
G = F(1, 100)
TAIL = F(192, 5)  # larger than (8/sigma)*(2*sqrt(2))**sigma


def root_floor(n, degree):
    if degree == 2:
        return isqrt(n)
    lo, hi = 0, 1 << ((n.bit_length() + degree - 1) // degree)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**degree <= n:
            lo = mid
        else:
            hi = mid
    return hi if hi**degree == n else lo


def root_ceil(n, degree):
    a = root_floor(n, degree)
    return a + (a**degree != n)


@cache
def inverse_power_hi(n, p, q):
    power = n**p
    scale = 1 << (70 + (power.bit_length() + q - 1)//q)
    return F(root_ceil((scale**q + power - 1)//power, q), scale)


@cache
def eighth_bracket(n):
    scale = 1 << 50
    low = root_floor(n * scale**8, 8)
    return F(low, scale), F(low + 1, scale)


@cache
def harmonic_prefix(n):
    return sum(F(1, j) for j in range(1, n+1)), sum(F(1, j*j) for j in range(1, n+1))


@cache
def log_two_bounds():
    m = 32
    low = 2 * sum(F(1, (2*j+1) * 3**(2*j+1)) for j in range(m))
    return low, low + F(2, (2*m+1)*3**(2*m+1)) / (1-F(1, 9))


def harmonic_bounds(k):
    R = 1 << k
    n = min(R, 1 << 10)
    h, h2 = harmonic_prefix(n)
    if n == R:
        return h, h, h2
    loglo, loghi = log_two_bounds()
    correction = (F(1, n) - F(1, R)) / 2
    curvature = (F(1, n*n) - F(1, R*R)) / 8
    return (h + (k-10)*loglo - correction,
            h + (k-10)*loghi - correction + curvature,
            h2 + F(1, n+1) - F(1, R+1))


@cache
def square_core(m):
    weight = {}
    for x in range(-m, m+1):
        for y in range(-m, m+1):
            n = x*x + y*y
            if n > 1:
                weight[n] = weight.get(n, 0) + (abs(x) + abs(y))**2
    return sum(w*inverse_power_hi(n, 31, 16) for n, w in weight.items()) / 4


def moment_hi(b):
    m = min(b, 32)
    outer = 32*(eighth_bracket(b)[1] - eighth_bracket(m)[0]) if b > m else 0
    return K + G*(square_core(m) + outer)


def ceil_scaled(x, digits=12):
    n = 10**digits
    return (x.numerator*n + x.denominator - 1)//x.denominator


def decimal_ceiling(x, digits=12):
    integer = ceil_scaled(x, digits)
    q, r = divmod(integer, 10**digits)
    return f"{q}.{r:0{digits}d}"


def sqrt_upper(x):
    n = 10**14
    return F(root_ceil((x.numerator*n*n + x.denominator-1)//x.denominator, 2), n)


def endpoint_row(k):
    R = 1 << k
    r = R**2
    h, hhi, h2lo = harmonic_bounds(k)
    b = int(h**2)
    assert int(hhi**2) == b
    B = root_ceil(R**6, 5)
    assert 1 <= b < B and 2*(R+B) < r
    U = 8*hhi - 4*h2lo
    V = 2*R*R - 6*R + 4*hhi + hhi*hhi
    mass = 2*R*R - 2*R + hhi
    short = moment_hi(b) * U / (h*h)
    far = TAIL * G * inverse_power_hi(B, 15, 8) * V / (h*h)
    cross = G * mass**2 * inverse_power_hi(r-2*(R-1), 31, 8) / (h*h)
    total = short + far + cross
    near = min(F(1), F((4*(R+B)+1)**2, r*r))
    win_energy = 32*G*eighth_bracket(B)[1]*U/(h*h)
    far_contact = G * mass**2 * inverse_power_hi(2*B+3, 31, 8) / (h*h)
    global_error = min(1+win_energy, near*(1+win_energy) + (1-near)*(short+far+far_contact))
    zero_tail_error = min(F(1), near + (1-near)*K*U/(h*h))
    return dict(k=k, bump_radius=R, separation=r, log10_r=f"{2*k*log10(2):.15g}",
                lower_cutoff=b, upper_cutoff=B,
                short_energy_upper=decimal_ceiling(short), far_energy_upper=decimal_ceiling(far),
                contact_upper=decimal_ceiling(cross, 60), linear_error_upper=decimal_ceiling(sqrt_upper(total)/2),
                two_end_error_upper=decimal_ceiling(total), torus_side=r,
                magnetization_mismatch_upper=decimal_ceiling(global_error),
                zero_tail_mismatch_upper=decimal_ceiling(zero_tail_error),
                near_pair_fraction_upper=decimal_ceiling(near, 40))


def quadrature(points, couplings, keep_x, keep_y):
    edges = np.array([(0,1), (0,2), (1,3), (2,3), (0,3), (1,2)])
    phase = np.arange(points) * (2*np.pi/points)
    t = np.stack(np.meshgrid(phase, phase, phase, indexing="ij"), axis=-1).reshape(-1, 3)
    angles = np.column_stack((np.zeros(len(t)), t))
    phi = angles[:, edges[:, 0]] - angles[:, edges[:, 1]]
    bond_sin, bond_cos = np.sin(phi), np.cos(phi)
    sx, sy = np.eye(4)[[0, 3]]
    dx, dy = (a[edges[:, 0]]-a[edges[:, 1]] for a in (sx, sy))
    mx = dx*keep_x
    my = dy*keep_y
    assert np.all(mx*dy == 0) and np.all(my*dx == 0)
    source = angles[:, 0]-angles[:, 3]
    f, s = np.cos(source), np.sin(source)
    prob = np.exp(bond_cos @ couplings)
    prob /= np.sum(prob)
    A, D, M, N = (bond_sin @ (couplings * d) for d in (dx, dy, mx, my))
    X, Y = A-M, D-N
    contact = bond_cos @ (couplings*dx*dy)
    C = prob @ f
    P = prob @ (s*(M-N)/2)
    C2 = prob @ (s*(M-N) - f*M*N)
    rhs = prob @ (f*(X*Y-contact))
    np.testing.assert_allclose([prob @ (s*A), prob @ (-s*D), C2+rhs], C, atol=3e-13, rtol=0)
    e_x, e_y = (couplings @ z**2 for z in (dx-mx, dy-my))
    assert abs(C-C2) <= (e_x*e_y)**.5 + couplings @ abs(dx*dy) + 1e-13
    return np.array([C, P, C2, rhs, prob @ (f*contact)])


def check_integrals():
    keep_x = np.array([1,0,0,0,0,0])
    keep_y = np.array([0,0,0,1,0,0])
    diag = float(G)*2**(-31/16)
    cases = ([float(K)]*4 + [diag, diag], [.7,.2,.6,.9,.31,.4], [.7,.2,.6,.9,0,.4])
    for i, couplings in enumerate(cases):
        v = [quadrature(n, np.array(couplings), keep_x, keep_y) for n in (23, 31)]
        np.testing.assert_allclose(*v, atol=5e-13, rtol=0)
        if i == 0:
            physical = v[-1]
    return physical


def check_square_geometry():
    """Compare the shell constants to complete bond sums on odd and even tori."""
    for side, R, b, B in ((23, 2, 1, 3), (32, 2, 1, 4), (39, 3, 2, 5)):
        steps = np.arange(side)
        wrapped = np.minimum(steps, side-steps)
        radius = np.maximum.outer(wrapped, wrapped)
        harmonic = np.r_[0., np.cumsum(1./np.arange(1, R+1))]
        H = harmonic[-1]
        a = H - harmonic[np.minimum(radius, R)]
        mass = 2*R**2 - 2*R + H
        V = 2*R**2 - 6*R + 4*H + H**2
        U = 8*H - 4*np.sum(1./np.arange(1, R+1)**2)
        nearest = sum(np.sum((a-np.roll(a, 1, axis=i))**2) for i in (0, 1))
        np.testing.assert_allclose([a.sum(), (a*a).sum(), nearest], [mass, V, U])
        assert np.count_nonzero(radius <= 2*(R+B)) == min(side, 4*(R+B)+1)**2

        r = side//2
        assert r > 2*(R+B)
        field = a/H
        short = far = contact = retained = 0.
        for dx in range(side):
            for dy in range(side):
                h = np.hypot(wrapped[dx], wrapped[dy])
                if h == 0:
                    continue
                J = float(K) if h == 1 else float(G)*h**(-31/8)
                diff = field-np.roll(field, (dx, dy), axis=(0, 1))
                energy = J*np.sum(diff**2)/2
                if h <= b:
                    short += energy
                elif h > B:
                    far += energy
                else:
                    retained += energy
                contact += J*np.abs(diff*np.roll(diff, r, axis=0)).sum()/2
        assert 0 < short <= float(moment_hi(b))*U/H**2 + 1e-13
        assert 0 < far <= float(TAIL*G)*B**(-15/8)*V/H**2
        assert 0 < retained <= 32*float(G)*B**(1/8)*U/H**2
        assert 0 < contact <= float(G)*mass**2/(H**2*(r-2*R+2)**(31/8))


def source_rows():
    rows = [endpoint_row(k) for k in range(4, 141)]
    assert float(rows[-1]["two_end_error_upper"]) < float(rows[-1]["linear_error_upper"])
    assert float(rows[0]["two_end_error_upper"]) > float(rows[0]["linear_error_upper"])
    return rows


def write_table(rows, path):
    with Path(path).open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
