"""Independent finite-size fits in a static Dirac model.

Run with Python 3.10+, mpmath, NumPy and SciPy. All radii are in fm.
No measured g, muonic line or finite-size shift is input. Numerical
checks only. The endpoints and comparisons are proved in Lean.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache
from math import log, pi, sqrt

import numpy as np
from check_bound import (
    COMPTON,
    INV_ALPHA,
    Field,
    assert_close,
    fermi,
    g_point,
    solve,
    sphere,
)
from mpmath import mp
from scipy.integrate import solve_bvp
from scipy.optimize import brentq
from scipy.special import expit

# CODATA 2022, physics.nist.gov/cuu/Constants/Table/allascii.txt
MASS_RATIO = 206.7682827
ELECTRON_EV = 0.51099895069e6
MUON_EV = 105.6583755e6
A0 = 2.3 / (4 * log(3))


@dataclass(frozen=True)
class Shape:
    a: float
    c: float  # ball radius for a=0

    def rms(self):
        if self.a == 0:
            return self.c * sqrt(3 / 5)
        return self.a * sqrt(moment(self.c / self.a, 4) / moment(self.c / self.a, 2))


@cache
def moment(h, j):
    """F_j(h) = integral from 0 to infinity of u^j/(1+exp(u-h))."""
    with mp.workdps(38):
        return float(-mp.factorial(j) * mp.polylog(j + 1, -mp.exp(h)))


def shape_for_rms(a, rms):
    return Shape(a, brentq(lambda c: Shape(a, c).rms() - rms, 0, 2 * rms, xtol=2e-14))


def coeff(k):
    # Euler transformation of the alternating Fermi series. The argument
    # expit(-|h|) is always <= 1/2. H_j denotes the j-th harmonic number.
    j = np.arange(1, k + 1, dtype=float)
    h = np.cumsum(1 / j)
    return np.array([h / j, (h**2 + np.cumsum(1 / j**2)) / j])


COEFF = coeff(54)


def fermi_pair(h):
    """F1 and F2 by Euler summation and reflection at h=0."""
    y = expit(-np.abs(h))
    a, b = np.polynomial.polynomial.polyval(y, COEFF.T) * y
    return (
        np.where(h > 0, pi**2 / 6 + h**2 / 2 - a, a),
        np.where(h > 0, (h**2 + pi**2) * h / 3 + b, b),
    )


def poisson(shape, r):
    """Evaluate -r V(r)/z without a spline or charge cutoff."""
    a, c = shape.a, shape.c
    if a == 0:
        x = np.minimum(r / c, 1.0)
        return x * (3 - x**2) / 2
    h = (c - r) / a
    f1, f2 = fermi_pair(h)
    return 1 - (r / a * f1 + f2) / moment(c / a, 2)


@dataclass(frozen=True)
class Level:
    energy: float  # fraction of rest energy
    de: float  # static shift from Coulomb energy
    dg: float | None  # 1s g shift, using scalar density
    flux: float | None  # 1s g shift, using magnetic current
    nodes: int


def collocation(Z, shape, mass=1.0, fine=False, *, kappa=-1):
    """Dirac circular and fine-structure partner levels.

    N=1,2,3. Either kappa=-N or kappa=N-1 (N>=2).
    In units of the lepton's reduced Compton wavelength t=Z*alpha*r/N.
    Use A=P/r^|kappa| and D=Q/(q*r^|kappa|) with q=Z*alpha/N.
    """
    if kappa not in (-3, -2, -1, 1, 2):
        raise ValueError(kappa)
    z = Z / INV_ALPHA
    k = abs(kappa)
    n = k if kappa < 0 else k + 1
    q = z / n
    u = n - k + sqrt(k * k - z * z)
    gamma = u / sqrt(u * u + z * z)
    eta0 = (n * n) / (u * u + z * z) / (1 + gamma)
    length = COMPTON / (mass * q)
    lo, hi = (-21, 52) if fine else (-16, 43)
    x = np.linspace(lo, log(hi), 651 if fine else 467)
    if shape.a == 0:
        x = np.sort(np.append(x, log(shape.c / length)))
    t = np.exp(x)

    def ode(x, f, par):
        (eta,) = par
        t = np.exp(x)
        v = poisson(shape, length * t)
        return np.array(
            [
                -(k + kappa) * f[0] - (t * (2 - q * q * eta) + z * q * v) * f[1],
                (n * v - t * eta) * f[0] - (k - kappa) * f[1],
            ]
        )

    def jac(x, f, par):
        (eta,) = par
        t = np.exp(x)
        v = poisson(shape, length * t)
        df = np.empty((2, 2, t.size))
        df[0, 0], df[1, 1] = -(k + kappa), -(k - kappa)
        df[0, 1], df[1, 0] = -(t * (2 - q * q * eta) + z * q * v), n * v - t * eta
        dp = np.array([q * q * t * f[1], -t * f[0]])[:, None]
        return df, dp

    left = float(poisson(shape, length * t[0]))

    def bc(y0, y1, par):
        (eta,) = par
        # Keep Newton trial steps in the gap for this boundary condition.
        eta = np.clip(eta, 1e-7, 1.0)
        ratio = np.sqrt(eta / (2 - eta * q * q))
        out = y1[1] - ratio * y1[0]
        if kappa < 0:
            return np.array(
                [y0[0] - 1, (2 * k + 1) * y0[1] - (n * left - t[0] * eta) * y0[0], out]
            )
        return np.array(
            [
                y0[1] + 1,
                (2 * k + 1) * y0[0] + (t[0] * (2 - q * q * eta) + z * q * left) * y0[1],
                out,
            ]
        )

    width = shape.rms() / length if kappa == -1 else 0.0
    seed = np.exp(width - np.sqrt(width**2 + t**2))
    initial = eta0 / (1 + 0.45 * width**1.5)
    if kappa < 0:
        y = np.array([seed, eta0 * seed * poisson(shape, length * t)])
    else:
        y = np.array([2 * t / (2 * k + 1) * seed, (t / (2 * k + 1) - 1) * seed])
    sol = solve_bvp(
        ode,
        bc,
        x,
        y,
        p=[initial],
        fun_jac=jac,
        max_nodes=60000,
        tol=6e-12 if fine else 3e-11,
    )
    if not sol.success:
        raise ArithmeticError(f'{Z=} {shape=} {kappa=} {mass=}: {sol.message}')
    assert 1e-7 < sol.p[0] < 1.0
    f, d = sol.y
    live = np.exp(sol.x) < 17
    assert np.min(f[live]) > 0
    assert np.sum(np.diff(np.sign(d[live])) != 0) == int(kappa > 0)
    de = q * q * (eta0 - sol.p[0])
    if kappa != -1:
        return Level(gamma + de, de, None, None, len(sol.x))

    # Gauss-Legendre integration over each collocation subinterval.
    cuts = sol.x
    q, w = np.polynomial.legendre.leggauss(8)
    step = np.diff(cuts)[:, None] / 2
    grid = (cuts[:-1, None] + step * (1 + q)).ravel()
    t = np.exp(grid)
    w = (step * w).ravel() * t**3
    a, d = sol.sol(grid)
    assert np.min(a[t < 18]) > 0
    norm = np.sum(w * (a * a + z * z * d * d))
    dg = (
        (4 / 3)
        * z
        * z
        * np.sum(w * (eta0 * (a * a + z * z * d * d) - 2 * d * d))
        / norm
    )
    flux = (8 / 3) * np.sum(w * t * a * d) / norm - g_point(z)
    assert_close("two g integrals", dg, flux, 2e-12 if fine else 8e-11)
    return Level(gamma + de, de, dg, flux, len(cuts))


def shooting(Z, shape, mass, fine):
    """Alternate formulation using check_bound.py and a spline potential."""
    if shape.a == 0:
        field = sphere(Z / INV_ALPHA, shape.c / COMPTON)
    else:
        # Only used for interior shapes with c > 0.
        field = fermi(Z, shape.rms(), 8193 if fine else 4097, True, diffuseness=shape.a)
        assert_close(
            "independent half-density radius", field.cuts[0] * COMPTON, shape.c, 5e-10
        )
    other = Field(
        "scaled",
        field.z,
        0,
        lambda r: field.profile(r / mass),
        tuple(edge * mass for edge in field.cuts),
    )
    return solve(other, fine)


def verify_poisson():
    for h in (-40, -10, -4, -1e-3, 0, 0.003, 4, 12):
        f1, f2 = fermi_pair(h)
        for i, f in enumerate((f1, f2), 1):
            expected = moment(h, i)
            assert_close("polylogarithms", f / expected, 1.0, 8e-15)


def match_e(Z, shape, target, scale_interval, fine):
    def residual(s):
        return collocation(Z, shape(s), fine=fine).de - target

    scale = brentq(residual, *scale_interval, xtol=2e-10, rtol=1e-12)
    return shape(scale)


def levels(Z, shape, fine, cross=True):
    pair = []
    for mass in [1.0, MASS_RATIO]:
        lev = collocation(Z, shape, mass, fine)
        if cross:
            shoot = shooting(Z, shape, mass, fine)
            assert_close("energy shift vs independent solver", lev.de, shoot.de, 3e-13)
            assert_close("g vs independent solver", lev.dg, shoot.dg, 8e-13)
        pair.append(lev)
    return pair


def test_shape(Z, rms, fine):
    ref = shape_for_rms(A0, rms)
    e, mu = levels(Z, ref, fine)
    print(f"Z={Z}  reference rms={rms:.5f}, a={ref.a:.9f}, c={ref.c:.9f} fm")
    print(
        f"static size shifts in eV  e={e.de * ELECTRON_EV:.9f} mu={mu.de * MUON_EV:.6f}    g shift={e.dg:.13g}"
    )
    print(
        "shape           a [fm]      c [fm]     rms [fm]    dE_e [neV]    dg [1e-12]   dE_mu [eV]"
    )
    peaks = []
    shapes = []
    for label, law, bounds in [
        ("ball", lambda c: Shape(0, c), (rms, 2 * rms)),
        ("sharper", lambda c: Shape(A0 - 0.03, c), (0.7 * rms, 1.5 * rms)),
        ("reference", None, None),
        ("softer", lambda c: Shape(A0 + 0.03, c), (0.7 * rms, 1.5 * rms)),
        ("c=0", lambda a: Shape(a, 0), (0.1 * rms, 0.7 * rms)),
    ]:
        shape = match_e(Z, law, e.de, bounds, fine) if law else ref
        x, y = levels(Z, shape, fine, cross=shape.c > 0) if law else (e, mu)
        assert_close("matched electron energy", x.de, e.de, 5e-14)
        change = (
            (x.de - e.de) * ELECTRON_EV * 1e9,
            (x.dg - e.dg) * 1e12,
            (y.de - mu.de) * MUON_EV,
        )
        peaks.append([shape.a / (shape.a + shape.c), shape.rms(), *change[1:]])
        shapes.append(shape)
        print(
            f"{label:11s} {shape.a:10.7f} {shape.c:11.7f} {shape.rms():12.8f} {change[0]:10.5f} {change[1]:14.4f} {change[2]:13.4f}"
        )
    assert np.all(np.diff(peaks, axis=0) * np.array([1, 1, -1, -1]) > 0)
    if Z == 50:
        assert_close("tin rms increase", peaks[3][1] - rms, 0.00039594, 2e-8)
        assert_close("tin g response in ppt", peaks[3][2], -67.082, 0.025)
        assert_close("tin muonic response in eV", peaks[3][3], -1739.93, 0.06)
    return shapes


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--fine", action="store_true")
    p.add_argument("--more", action="store_true", help="also test Pb and U scales")
    args = p.parse_args()
    verify_poisson()
    test_shape(50, 4.6393, args.fine)
    if args.more:
        for Z, rms in [(82, 5.5012), (92, 5.8569)]:
            test_shape(Z, rms, args.fine)


if __name__ == "__main__":
    main()
