"""Linear response to a cosine long-range tail on a square spin-wave torus.

The reference measure is the nearest-neighbor Gaussian field with the constant
mode removed and no winding sectors. Its action is K/2 times the sum of squared
angle differences over unoriented nearest-neighbor bonds, K = 1/(2*pi*eta).
The perturbation to the action is -g/2 times the sum over sites and all torus
displacements with minimum-image length r > 1 of cos(theta[i+r]-theta[i]) /
r**(2+sigma). The factor of 1/2 removes double counting. The tail is kept as a
cosine. This calculation evaluates the derivative at g=0 only.

For C_L at separation L/2, U_L = d(log C_L)/dg and S_L = (U_L-U_{L/2})/log 2.
The last column is Q_L = (S_L-S_{L/2})/(S_{L/2}-S_{L/4}). In the crossover
window the linearized RG predicts Q_L tends to 2**(2-sigma-eta), even though
the individual increments can converge quite slowly.

Run with Python 3 and NumPy: python xy_tail_response.py
"""

import argparse
import math

import numpy as np


def gaussian_covariance(size, eta):
    wave = 4 * np.sin(np.pi * np.fft.fftfreq(size)) ** 2
    laplacian = wave[:, None] + wave[None, : size // 2 + 1]
    laplacian[0, 0] = np.inf
    return np.fft.irfft2(2 * np.pi * eta / laplacian, s=(size, size), axes=(0, 1))


def weighted_tail(covariance, sigma):
    size = covariance.shape[0]
    index = np.arange(size)
    distance_squared = np.minimum(index, size - index) ** 2
    radius_squared = distance_squared[:, None] + distance_squared[None, :]
    weight = np.zeros_like(covariance)
    included = radius_squared > 1
    weight[included] = radius_squared[included] ** (-1 - sigma / 2)
    return weight * np.exp(covariance - covariance[0, 0])


def log_correlation_response(size, eta, sigma, direct=False):
    """Return d log <cos(theta[L/2]-theta[0])> / dg at zero tail strength."""
    covariance = gaussian_covariance(size, eta)
    weight = weighted_tail(covariance, sigma)
    dipole = np.roll(covariance, size // 2, axis=0) - covariance

    # The covariance of two cosines divided by their mean values is cosh(D)-1,
    # where D is the covariance of their angle differences. For a displaced
    # second bond, D is the difference between two translates of dipole.
    if direct:
        total = 0.0
        for offset in np.argwhere(weight > 0):
            bond = tuple(offset)
            difference = np.roll(dipole, bond, axis=(0, 1)) - dipole
            total += weight[bond] * np.sum(2 * np.sinh(difference / 2) ** 2)
        return float(total / 2)

    # The symmetric weight supplies both exponentials in cosh. Replacing each
    # exponential by expm1 adds a displacement-independent constant, which
    # cancels when we subtract the value at zero displacement.
    positive = np.fft.rfft2(np.expm1(dipole))
    negative = np.fft.rfft2(np.expm1(-dipole))
    cross = np.fft.irfft2(positive * negative.conj(), s=(size, size), axes=(0, 1))
    return float(np.sum(weight * (cross - cross[0, 0])) / 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--sigma", type=float, default=15 / 8)
    parser.add_argument("--eta", type=float, nargs="+", default=[1 / 16, 1 / 8, 3 / 16])
    parser.add_argument("--max-power", type=int, default=10, help="maximum L is 2**max-power")
    args = parser.parse_args()
    if not math.isfinite(args.sigma) or args.sigma <= 0 or not all(0 < eta < 0.25 for eta in args.eta):
        parser.error("choose positive finite sigma and 0 < eta < 1/4 on the quasi-ordered line")
    if args.max_power < 6:
        parser.error("use max-power >= 6 to form a ratio from at least four sizes")

    for eta in args.eta:
        direct = log_correlation_response(8, eta, args.sigma, direct=True)
        fast = log_correlation_response(8, eta, args.sigma)
        np.testing.assert_allclose(fast, direct, rtol=1e-11, atol=1e-13)
        print(f"\neta={eta:g}, sigma={args.sigma:g}")
        if 1.75 < args.sigma < 2:
            expected_ratio = 2 ** (2 - args.sigma - eta)
            print(f"weak-tail prediction Q={expected_ratio:.8f}")
        print("L      dlogC/dg        -deta_eff/dg    Q")
        previous_response = previous_slope = previous_change = None
        for power in range(3, args.max_power + 1):
            size = 2**power
            response = log_correlation_response(size, eta, args.sigma)
            slope = None if previous_response is None else (response - previous_response) / math.log(2)
            change = None if previous_slope is None else slope - previous_slope
            ratio = None if previous_change in (None, 0.0) else change / previous_change
            slope_str = "-" if slope is None else f"{slope:.8f}"
            ratio_str = "-" if ratio is None else f"{ratio:.8f}"
            print(f"{size:<6} {response:<15.8f} {slope_str:<15} {ratio_str}")
            previous_response, previous_slope, previous_change = response, slope, change


if __name__ == "__main__":
    main()
