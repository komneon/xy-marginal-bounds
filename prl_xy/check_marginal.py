"""Independent finite-torus checks for the contours in marginal_decay.md.

The first check computes every unordered bond explicitly. The second uses
the Fourier correlation of exp(field) and exp(-field) to sum all bonds.
The last check integrates the spin angles themselves on a four-site graph.
"""

from math import log, pi

import numpy as np


def torus_distances(side, center):
    steps = np.arange(side)
    x = (steps - center[0] + side / 2) % side - side / 2
    y = (steps - center[1] + side / 2) % side - side / 2
    return np.hypot(x[:, None], y[None, :])


def two_peaks(side, radius, centers, loglog):
    def peak(center):
        distance = np.clip(torus_distances(side, center), 1, radius)
        if loglog:
            return np.log1p(log(radius)) - np.log1p(np.log(distance))
        return .11 * (log(radius) - np.log(distance))
    return peak(centers[0]) - peak(centers[1])


def displacement_cost(field):
    positive, negative = np.expm1(field), np.expm1(-field)
    cross = np.fft.fftn(positive) * np.conj(np.fft.fftn(negative))
    return (4 * np.sinh(field / 2)**2).sum() + np.fft.ifftn(cross.real).real


def tail_kernel(side, delta):
    h = torus_distances(side, (0, 0))
    return np.power(h, -4 + delta, out=np.zeros_like(h), where=h > 1)


def explicit_costs(a, v, delta, middle=None):
    side = len(a)
    kernel = tail_kernel(side, delta).ravel()
    i, j = np.triu_indices(side * side, k=1)
    ix, iy = np.divmod(i, side)
    jx, jy = np.divmod(j, side)
    index = ((ix-jx) % side) * side + (iy-jy) % side
    weights = kernel[index]
    def cost(f):
        return 2 * np.sinh((f.ravel()[i] - f.ravel()[j]) / 2)**2
    ca, cv = cost(a), cost(v)
    costs = [ca, cv, ca * cv]
    if middle is not None:
        costs.append(ca * cv * cost(middle))
    return np.array([weights @ c for c in costs])


def fourier_costs(a, v, delta, middle=None):
    weight = tail_kernel(len(a), delta) / 2
    ca, cv = displacement_cost(a), displacement_cost(v)
    mixed = (displacement_cost(a+v) + displacement_cost(a-v)) / 2 - ca - cv
    costs = [ca, cv, mixed]
    if middle is not None:
        cw = displacement_cost(middle)
        def cosh_pair(x, y):
            return (displacement_cost(x+y) + displacement_cost(x-y)) / 2
        triple_mean = sum(displacement_cost(a + i*v + j*middle)
                          for i in (-1, 1) for j in (-1, 1)) / 4
        costs.append(triple_mean - cosh_pair(a, v) - cosh_pair(a, middle)
                     - cosh_pair(v, middle) + ca + cv + cw)
    return np.array([(weight * c).sum() for c in costs])


def angular_check(couplings, edges, a, v, pair, inner_pair, points):
    first = 2 * np.sinh((a[edges[:, 0]]-a[edges[:, 1]]) / 2)**2
    second = 2 * np.sinh((v[edges[:, 0]]-v[edges[:, 1]]) / 2)**2
    t = np.arange(points) * (2*pi/points)
    angles = np.column_stack((np.zeros(points**3), np.stack(
        np.meshgrid(t, t, t, indexing="ij"), axis=-1).reshape(-1, 3)))
    cosines = np.cos(angles[:, edges[:, 0]] - angles[:, edges[:, 1]])

    def measure(j):
        w = np.exp(cosines @ j)
        return w / w.sum(), w.mean()

    w, z = measure(couplings)
    _, z1 = measure(couplings * (1+first))
    c = w @ np.cos(angles[:, pair[0]] - angles[:, pair[1]])
    assert abs(c) <= np.exp(-a[pair[0]]+a[pair[1]]) * z1/z + 1e-12
    nodes, weights = np.polynomial.legendre.leggauss(12)
    gain = 0.
    for node, weight in zip(nodes, weights):
        jt = couplings * (1 + ((node+1)/2) * first)
        wt, _ = measure(jt)
        ct = wt @ np.cos(angles[:, inner_pair[0]] - angles[:, inner_pair[1]])
        assert abs(ct) <= np.exp(-v[inner_pair[0]]+v[inner_pair[1]] + jt @ second) + 1e-12
        gain += (weight/2) * (wt @ cosines) @ (couplings*first)
    np.testing.assert_allclose(gain, log(z1/z), rtol=0, atol=2e-13)
    return np.array([c, gain])


def check_periodic_images():
    """Compare explicit image sums, their analytic remainder and both normalisations."""
    for side in (5, 8):
        signed = (np.arange(side) + side//2) % side - side//2
        x, y = np.meshgrid(signed, signed, indexing="ij")
        x, y = x.ravel()[1:], y.ravel()[1:]
        h2 = x*x+y*y
        for exponent, factor in ((4., 49.), (31/8, 51.)):
            bare = h2**(-exponent/2)
            partial = bare.copy()
            for j in range(1,13):
                shell = [(a,b) for a in range(-j,j+1) for b in range(-j,j+1)
                         if max(abs(a),abs(b)) == j]
                assert len(shell) == 8*j
                for a,b in shell:
                    partial += ((x+side*a)**2+(y+side*b)**2)**(-exponent/2)
            remainder = 8*(2/side)**exponent * 12**(2-exponent)/(exponent-2)
            assert np.all(bare <= partial) and np.all(partial+remainder <= factor*bare)
    total = tail_kernel(128, 0).sum()
    np.testing.assert_allclose(total, 2.026184317328374, rtol=2e-14)
    print(f"Minimum-image L=128 normalisation b={4/total:.10f}, matched J_LR={.01*total/4:.10f}.")


def main():
    check_periodic_images()
    for side in (13, 16):
        r = side // 4
        a = two_peaks(side, r, ((.25, -.1), (side//2+.25, -.1)), False)
        for offset in (0, 2):
            v = two_peaks(side, r, ((offset, .35), (side//2+offset, .35)), True)
            for middle in (v, two_peaks(side, r, ((.1, 1.2), (.1, 1.2+side//2)), True)):
                for delta in (0., .125):
                    np.testing.assert_allclose(fourier_costs(a, v, delta, middle),
                                               explicit_costs(a, v, delta, middle),
                                               rtol=1e-10, atol=1e-11)
    print("Odd/even tori, overlapping and separated probes: direct and Fourier triple costs agree.")

    edges = np.array([(0, 1), (0, 2), (1, 3), (2, 3), (0, 3), (1, 2)])
    for delta in (0., .125):
        j = np.array([1.2]*4 + [.01*2**((-4+delta)/2)]*2)
        args = (j, edges, np.array([.3, -.1, .12, -.27]),
                np.array([.05, .4, -.45, .02]), (0, 3), (1, 2))
        q1, q2 = (angular_check(*args, points) for points in (23, 31))
        np.testing.assert_allclose(q1, q2, rtol=0, atol=3e-13)
        print(f"delta={delta:g}: C(0,3)={q2[0]:.10f}, log partition gain={q2[1]:.10f}")

    print("Marginal kernel, exact finite-grid sums over displacements")
    print("L    R    inner cost    mixed cost")
    for side in (64, 128, 256, 512):
        r = side // 32
        a = two_peaks(side, r, ((0, 0), (side//2, 0)), False)
        v = two_peaks(side, r, ((.25, -.125), (side//2+.25, -.125)), True)
        _, inner, mixed = fourier_costs(a, v, 0.)
        print(f"{side:3}  {r:3}    {inner:.6f}      {mixed:.7f}")

    p = 2-2*pi**2/25
    assert p > 6/5 and (.04/.01)**8 == 65536
    for g in (.01, .04, 1., 100.):
        epsilon = 1/(1+2*pi**2*g)
        np.testing.assert_allclose(2*epsilon-2*pi**2*g*epsilon**2, epsilon+epsilon**2)
    for radius in (1, 2, 7, 100):
        k = np.arange(1, radius+1)
        slopes = (1/(radius**2 + k*k)).sum()
        assert 2/radius**2 + 8*slopes <= 2/radius**2 + 2*pi/radius
    print(f"Inner exponent at G=1/25: {p:.9f}. Target trial radius: 65536.")


if __name__ == "__main__":
    main()
