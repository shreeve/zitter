"""Independent numerical calibration of the static Dirac bounds.

Python 3.10+, mpmath, SciPy and NumPy. Uses real interior power series and
the decaying Coulomb solution outside. The separate phase solver provides
a check on the energy branch and computes the magnetic current directly.
Numerical evidence only. No fitted numerical root or matching result enters a proof.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from check_bound import COMPTON, INV_ALPHA, assert_close, fermi, g_point, shells, solve
from mpmath import mp


def mpval(x):
    return mp.mpf(str(x))


def gamma(z):
    return mp.sqrt(1 - z * z)


def interior(z, rad, w, e, x=1):
    """Center coupling z-w and shell coupling w at rad, in m=1 units.

    Return P, Q at x=r/rad with default x=1 at the interface.
    Two successive small terms avoid stopping at an alternating zero.
    """
    core = z - w
    a = w + rad * (e - 1)
    c = w + rad * (e + 1)
    g = gamma(core)
    p, q = mp.one, core / (1 + g)
    upper, lower = p, q
    small = False
    for n in range(1, 900):
        d = n * (n + 2 * g)
        p, q = (
            (-(n + g + 1) * c * q - core * a * p) / d,
            ((n + g - 1) * a * p - core * c * q) / d,
        )
        upper += p * x**n
        lower += q * x**n
        tiny = abs(p) + abs(q) < mp.eps
        if small and tiny:
            return x**g * upper, x**g * lower
        small = tiny
    raise ArithmeticError("interior series did not converge")


def exterior(z, rad, e, full=False):
    """Tricomi solution of the two first-order Coulomb equations."""
    k = gamma(e)
    x = 2 * k * rad
    chi = k / (1 + e)
    g = gamma(z)
    a, b = g - z * e / k, 1 + 2 * g
    u = mp.hyperu(a, b, x)
    v = a / (1 + z / k) * (u - x * mp.hyperu(a + 1, b + 1, x))
    scale = x**g * mp.exp(-x / 2) if full else 1
    return (u + v) * scale, chi * (u - v) * scale


def match(z, rad, w, e):
    p, q = interior(z, rad, w, e)
    out, small = exterior(z, rad, e)
    return q * out - p * small


def magnetic(z, rad, w, e):
    """Compute g-g0 by implicit differentiation at fixed nuclear charge."""
    fh = mp.diff(lambda h: match(z, h, w, e), rad)
    fe = mp.diff(lambda u: match(z, rad, w, u), e)
    return 4 * (e - gamma(z) - rad * fh / fe) / 3


def shell_energy(z, rad, seed):
    g = gamma(z)
    de = mp.findroot(lambda s: match(z, rad, z, g + s), (seed * mp.mpf("0.95"), seed))
    assert 0 < de < 1 - g
    return de


def shell_radius(z, de, seed):
    e = gamma(z) + de
    rad = mp.findroot(lambda h: match(z, h, z, e), (seed, seed * mp.mpf("1.05")))
    assert rad > 0
    return rad


def check_states(z, rad, w, e):
    """Substitute both solutions back into the original Dirac system."""

    def equations(y, potential, r):
        p, q = y(r)
        assert p > q > 0
        dp = mp.diff(lambda t: y(t)[0], r)
        dq = mp.diff(lambda t: y(t)[1], r)
        tolerance = mp.sqrt(mp.eps)
        assert abs(dp - p / r + (1 + e - potential) * q) < tolerance
        assert abs(dq + q / r - (e - 1 - potential) * p) < tolerance

    r = rad * mpval("0.61")
    equations(lambda t: interior(z, rad, w, e, t / rad), -(z - w) / r - w / rad, r)
    for r in (rad * mpval("1.17"), 1 / z):
        assert r > rad
        equations(lambda t: exterior(z, t, e, True), -z / r, r)
    assert abs(match(z, rad, w, e)) < mp.sqrt(mp.eps)
    if w == z:
        # The regular free solution inside a hollow shell is elementary.
        p, q = interior(z, rad, z, e)
        c = z + (1 + e) * rad
        y = mp.sqrt(c * (z + (e - 1) * rad))
        assert abs(q / p - (1 - y * mp.cot(y)) / c) < mp.sqrt(mp.eps)


def magnetic_radius(z, dg, de, rad):
    """The magnetic reading alone gives a lower limit on rms radius."""

    def residual(r):
        d = shell_energy(z, r, de)
        return (magnetic(z, r, z, gamma(z) + d) - dg) / dg

    h = mp.findroot(residual, (rad * mpval("0.97"), rad))
    assert h > 0 and abs(residual(h)) < mp.sqrt(mp.eps)
    return h


@dataclass
class Pair:
    re: mp.mpf  # minimum rms radius from E
    rg: mp.mpf  # minimum rms radius from g
    cap: mp.mpf  # maximum magnetic shift from E
    h: mp.mpf  # minimum support radius from both
    w: mp.mpf  # coupling on outer shell of the minimizer


def inverse(z, de, dg, seed, fine):
    """Calibrate from both readings and check by direct independent propagation.

    Intended for the subcritical ions and small finite-size shifts below.
    Return None if the central values overrun the magnetic ceiling. Rounding
    is important when the last quoted digit is comparable to this margin.
    """
    e = gamma(z) + de
    assert gamma(z) < e < 1 and 4 * de / 3 < dg
    re = shell_radius(z, de, seed)
    check_states(z, re, z, e)
    cap = magnetic(z, re, z, e)
    rg = magnetic_radius(z, dg, de, re)
    if dg > cap:
        assert rg > re
        print(
            f"   Central pair above shell limit by {float(dg - cap):.3e}, check printed rounding."
        )
        return None
    assert rg <= re

    def trial(x):
        h = re * x
        w = mp.findroot(lambda a: match(z, h, a, e), (0, z / 2))
        return w, magnetic(z, h, w, e)

    # Sample the strictly decreasing branch until the target is bracketed.
    lower, upper = mp.one, mpval("1.35")
    last = cap
    for _ in range(12):
        w, g = trial(upper)
        assert 0 < w <= z and 4 * de / 3 < g < last
        if g <= dg:
            break
        lower, upper, last = upper, 2 * upper, g
    else:
        raise ArithmeticError("failed to bracket the outer radius")
    x = mp.findroot(lambda x: (trial(x)[1] - dg) / de, (lower, upper))
    h = re * x
    w, g = trial(x)
    assert lower <= x <= upper and 0 < w <= z
    assert abs(g - dg) < mp.sqrt(mp.eps) * de
    assert re <= h * mp.sqrt(w / z)
    check_states(z, h, w, e)

    # The separate computation uses phase matching and direct current
    # quadrature. Include scalar and residual comparisons as tighter checks.
    frac = float(w / z)
    model = shells("reconstructed", float(z), [(1 - frac, 0.0), (frac, float(h))])
    sol = solve(model, fine)
    tol = (6e-13 if fine else 5e-12) * float(z**2)
    assert_close("energy vs phase", sol.de, float(de), tol)
    assert_close("magnetic vs phase", sol.dg, float(dg), tol)
    direct = sol.g - g_point(float(z))
    assert_close(
        "g vs independent current", direct, float(dg), 4e-12 if fine else 4e-11
    )
    reduced = dg - 4 * (1 + 2 * gamma(z)) * de / 3
    assert_close("reduced g", sol.shift, float(reduced), tol)
    return Pair(re, rg, cap, h, w)


def report(label, de, dg, z, pair):
    def fm(r):
        return float(r * mpval(COMPTON))

    a = pair
    print(
        f"{label:12s} {float(de):13.7g} {float(dg):13.7g} {float(a.cap):13.7g} "
        f"{fm(a.rg):10.6f} {fm(a.re):10.6f} {fm(a.h):10.6f} "
        f"{float(a.w / z):11.8f} {fm(a.h * mp.sqrt(a.w / z)):10.6f}"
    )


# Z, nominal rms radius (fm), 1s Fermi energy and magnetic entries,
# then 1s Skyrme entries. Valuev et al. (2020) Tables III and IV.
# Treat each central decimal as supplied. No artificial extra precision.
REFERENCE = [
    (20, 3.4776, "2.8502e-8", "1.1311e-7", "2.8502e-8", "1.1311e-7"),
    (50, 4.6250, "3.7859e-6", "1.4407e-5", "3.7860e-6", "1.4408e-5"),
    (82, 5.5012, "1.3147e-4", "4.5292e-4", "1.3147e-4", "4.5291e-4"),
]


def published(fine):
    print("Printed central values (digits of inputs matter)")
    for Z, rms, de, dg, sk_e, sk_g in REFERENCE:
        z = Z / mpval(INV_ALPHA)
        rad = mpval(rms) / mpval(COMPTON)
        for model, d, g in (("Fermi", de, dg), ("Skyrme", sk_e, sk_g)):
            d, g = mpval(d), mpval(g)
            fit = inverse(z, d, g, rad, fine)
            if fit is not None:
                report(f"{Z} {model}", d, g, z, fit)
            if Z == 50 and model == "Skyrme":
                assert fit is not None
                assert 5.22 < float(fit.h) * COMPTON < 5.24
                assert float(fit.re) * COMPTON < rms
    z = 50 / mpval(INV_ALPHA)
    rad = mpval("4.625") / mpval(COMPTON)
    # Additional row printed as 1.411(1) with 3.786(3). The outer
    # coordinates widen the energy uncertainty by one last-place unit.
    print("Low tin row and diagnostic corners")
    for label, d, g, lo, hi in [
        ("50 low", "3.786e-6", "1.411e-5", 74.10, 74.11),
        ("50 lower H", "3.782e-6", "1.412e-5", 68.49, 68.50),
        ("50 upper H", "3.790e-6", "1.410e-5", 79.71, 79.72),
    ]:
        d, g = mpval(d), mpval(g)
        fit = inverse(z, d, g, rad, fine)
        report(label, d, g, z, fit)
        assert lo < float(fit.h) * COMPTON < hi
        assert float(fit.h * mp.sqrt(fit.w / z)) * COMPTON > 4.627
    # Independent empirical check of the certified thin-shell input.
    h = mpval("0.01197658")
    de = shell_energy(z, h, mpval("3.79e-6"))
    assert de > mpval("3.790e-6")
    print("Thin-shell energy at mR=0.01197658:", mp.nstr(de, 14))


def smooth(fine):
    print("Forward Fermi models with fitted RMS (not rounded readings)")
    rows = []
    for Z, rms in [
        (6, 2.4703),
        (14, 3.1223),
        (20, 3.4776),
        (50, 4.625),
        (82, 5.5012),
        (92, 5.8569),
    ]:
        z = Z / mpval(INV_ALPHA)
        gamma_z = gamma(z)
        rad = mpval(rms) / mpval(COMPTON)
        model = fermi(Z, rms, 6401 if fine else 3201, True)
        sol = solve(model, fine)
        de = mpval(sol.de)
        # Use the small remainder directly. An uncorrelated rounding error
        # in the two leading terms can overwhelm the radius dependence.
        dg = 4 * (1 + 2 * gamma_z) * de / 3 + mpval(sol.shift)
        assert_close("correlated g", float(dg), sol.dg, 3e-11 * float(z) ** 2)
        fit = inverse(z, de, dg, rad, fine)
        assert fit.rg < fit.re < rad < fit.h
        report(f"{Z} fitted", de, dg, z, fit)
        reference = next((row for row in REFERENCE if row[0] == Z), None)
        if reference:
            for value, s in [(de, reference[2]), (dg, reference[3])]:
                # Half the last place plus a very small solver allowance.
                units = int(s.split("e")[1]) - len(s.split(".")[1].split("e")[0])
                assert_close(f"Fermi Z={Z}", float(value), float(s), 0.501 * 10**units)
        rows.append((Z, *model.radii, float(fit.h) * COMPTON))
    print(" Z      RMS      cube     M3/M2    H(min)   all radii in fm")
    for Z, rms, cube, weighted, support in rows:
        print(f"{Z:2d} {rms:8.5f} {cube:8.5f} {weighted:8.5f} {support:8.5f}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fine",
        action="store_true",
        help="tighten matching precision and ODE settings",
    )
    args = parser.parse_args()
    mp.dps = 50 if args.fine else 35
    print(
        "Label         delta E/m       delta g         g cap       R_g        R_E      min H         w/z    RMS of pair"
    )
    print("g cap is the allowed maximum of delta g. Radii in fm. Numerical roots only.")
    published(args.fine)
    smooth(args.fine)
