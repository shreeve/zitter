"""Two independent calculations of critical screening lengths.

Run: python3 scripts/check_bound_plasma.py [--fine] [--more]
Needs Python 3.10+, SciPy and mpmath. No Lean files or numerical
eigenvalues are read. See paper/plasma.tex for the analytic certificates.

z = Z alpha, D is measured in reduced Compton lengths, d = z D is
the dimensionless scaled length. x = r/D, S = exp(-x) for the
Debye potential. Also tests S = max(0,1-x) for a neutral thin shell.
No spinor is cut off at the shell. The free exterior supplies a
boundary direction. Python checks are numerical, including the
printed extra digits. All rigorous comparisons are proved in Lean.
"""

from argparse import ArgumentParser
from itertools import pairwise
from math import atan2, cos, exp, log, pi, sin, sqrt

from mpmath import mp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def members(N):
    for i in range(2 * N - 1):
        yield (1 if i % 2 else -1) * (1 + i // 2), N - 1 - (i + 1) // 2


def seed(z, k):
    g = sqrt(k * k - z * z)
    if k < 0:
        return (g - k, 1.0)
    return (z * z / (g + k), -1.0)


def cutangle(z, k, n, d, fine=False, model="debye"):
    """Outward and inward angles of (P,Y) in t=log(x).
    Match the unwrapped phase at x=1, using n for its radial branch.
    """
    if not (0 <= z < 1 and k and n >= 0 and d > 0 and model in ("debye", "shell")):
        raise ValueError((z, k, n, d, model))

    def rad(t, a):
        u = exp(t)
        x = d * u
        y = a[0]
        S = exp(-u) if model == "debye" else 1.0 - u
        return ((2 * x + z * z * S) * sin(y) ** 2 + S * cos(y) ** 2 + k * sin(2 * y),)

    def integrate(t0, a):
        out = solve_ivp(
            rad,
            (t0, 0.0),
            [a],
            method="DOP853",
            rtol=7e-14 if fine else 1e-12,
            atol=3e-15 if fine else 1e-14,
            max_step=0.15 if fine else 0.36,
        )
        if not out.success:
            raise ArithmeticError(out.message)
        return out.y[0, -1]

    P, y = seed(z, k)
    a = integrate(-40.0 if fine else -32.0, atan2(y, P))
    end = (80.0 if fine else 50.0) if model == "debye" else 1.0
    b = atan2(max(-k - 0.5, 0.0), d * end)
    if model == "debye":
        b = integrate(log(end), b)
    return a - b - n * pi


def cut(z, k, n, fine=False, model="debye"):
    def mismatch(d):
        return cutangle(z, k, n, d, fine, model)

    N = abs(k) + int(k > 0) + n
    lo, hi = 0.25 * N * N, 2.9 * N * N
    for _ in range(30):
        if mismatch(lo) <= 0:
            break
        lo /= 2
    for _ in range(30):
        if mismatch(hi) >= 0:
            break
        hi *= 2
    return brentq(mismatch, lo, hi, xtol=4e-14, rtol=5e-15)


def determinant(z, k, d, fine=False, model="debye"):
    """Frobenius series from zero plus Taylor continuation from infinity.
    The inward and outward coefficient recurrences use the spinor
    components and ordinary radius. Neither uses an angle, an ODE
    library, the sign theorem, or an energy expansion.
    """
    w = z * z
    g = mp.sqrt(k * k - w)
    # x=r/D. Threshold equations:
    # x P' = -k P - (2 d x + w S) Y, x Y' = S P + k Y.
    # Here d=zD, S=exp(-x) or 1-x, and Y=Q/z.
    # Divide both functions by x^g at zero.
    p0, y0 = (g - k, mp.one) if k < 0 else (w / (g + k), -mp.one)
    p = [mp.mpf(p0)]
    y = [mp.mpf(y0)]
    order = 145 if fine else 96
    coeff = [(-1) ** i / mp.factorial(i) for i in range(order + 1)]
    if model == "shell":
        coeff[2:] = [mp.zero] * (order - 1)
    for i in range(1, order + 1):
        source_p = -2 * d * y[-1] - w * mp.fdot(coeff[1 : i + 1], y[::-1])
        source_y = mp.fdot(coeff[1 : i + 1], p[::-1])
        denominator = i * (i + 2 * g)
        p.append(((i + g - k) * source_p - w * source_y) / denominator)
        y.append((source_p + (i + g + k) * source_y) / denominator)
    a, b = mp.fsum(p), mp.fsum(y)
    # Exact minimal direction at the neutral shell. For the
    # exponential, initialize in the free tail well beyond the match,
    # and increase the cutoff and series order on the second run.
    end = mp.mpf(98 if fine else 62) if model == "debye" else mp.one
    u, v = mp.one, mp.mpf(max(-2 * k - 1, 0)) / (2 * d * end)
    count = 93 if fine else 65
    while end > 1:
        es = mp.exp(-end)
        p, y = [u], [v]
        for i in range(count):
            # Taylor coefficients about the positive point end.
            dx = end * (i + 1)
            s = i + 1
            f = (-k - i) * p[i] - 2 * d * (end * y[i] + (y[i - 1] if i else 0))
            p.append((f - w * es * mp.fdot(coeff[:s], y[::-1])) / dx)
            y.append(((k - i) * y[i] + es * mp.fdot(coeff[:s], p[-2::-1])) / dx)
        x = max(mp.one, end * mp.mpf("0.72"))
        u, v = mp.polyval(p[::-1], x - end), mp.polyval(y[::-1], x - end)
        end = x
    return (a * v - b * u) / mp.sqrt((a * a + b * b) * (u * u + v * v))


def cross_check(z, k, estimate, fine=False, model="debye"):
    with mp.workdps(64 if fine else 45):
        z = mp.mpf(z)
        r = mp.mpf(estimate)
        eps = mp.mpf("2e-10") * (1 + r)

        def error(x):
            return determinant(z, k, x, fine, model)

        a, b = error(r - eps), error(r + eps)
        if a * b >= 0:
            raise ArithmeticError((k, float(r), float(a), float(b)))
        # Interpolated zero for comparison, not a proof of an enclosure.
        return r - eps - 2 * eps * a / (b - a)


# The solver never uses these intervals for bracketing. They are
# checked *after* both calculations have finished. See iron_catalogue.
IRON = {
    (-1, 0): (0.83574, 0.835743),
    (-1, 1): (3.195833, 3.195836),
    (1, 0): (4.506577, 4.50658),
    (-2, 0): (4.535342, 4.535345),
    (-1, 2): (7.115708, 7.115711),
    (1, 1): (8.810535, 8.810538),
    (-2, 1): (8.854952, 8.854955),
    (2, 0): (10.927442, 10.927445),
    (-3, 0): (10.941473, 10.941476),
    (-1, 3): (12.60238, 12.602383),
    (1, 2): (14.641212, 14.641215),
    (-2, 2): (14.700434, 14.700437),
    (2, 1): (17.176937, 17.17694),
    (-3, 1): (17.196398, 17.196401),
    (3, 0): (20.052351, 20.052353),
    (-4, 0): (20.061587, 20.06159),
    (-1, 4): (19.657631, 19.657634),
    (1, 3): (22.013147, 22.01315),
    (-2, 3): (22.086899, 22.086902),
    (2, 2): (24.938037, 24.93804),
    (-3, 2): (24.962581, 24.962584),
    (3, 1): (28.232997, 28.233),
    (-4, 1): (28.245026, 28.245029),
    (4, 0): (31.891332, 31.891335),
    (-5, 0): (31.898203, 31.898206),
}


def verify(z, levels=5, fine=False, model="debye", iron=False):
    print(f"{model}   z={mp.nstr(z, 14)}")
    print("N  kappa  nodes     scaled length      phase minus series")
    answer = {}
    errors = []
    for N in range(1, levels + 1):
        row = []
        for k, n in members(N):
            est = cut(float(z), k, n, fine, model)
            second = cross_check(z, k, est, fine, model)
            err = float(est - second)
            errors.append(abs(err))
            print(f"{N:1d} {k:6d} {n:6d} {float(second):18.11f}   {err:+.2e}")
            if iron:
                lo, hi = IRON[k, n]
                assert lo < est < hi and lo < second < hi
            if n > 0:
                assert second > answer[k, n - 1]
            row.append(second)
            answer[k, n] = second
        if z > 0:
            assert all(a < b for a, b in pairwise(row))
        else:
            for j, (a, b) in enumerate(pairwise(row)):
                if j % 2:
                    assert abs(a - b) < mp.mpf("1e-10")
                else:
                    assert a < b
    if iron:
        assert IRON.keys() == answer.keys()
    print("largest absolute difference", max(errors))
    assert max(errors) < (2e-10 if fine else 2e-8)
    return answer


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fine",
        action="store_true",
        help="increase both orders, distances and tolerances",
    )
    parser.add_argument(
        "--more",
        action="store_true",
        help="include other charges and the neutral shell",
    )
    args = parser.parse_args()
    mp.dps = 68
    alpha = 1 / mp.mpf("137.035999177")
    fe = verify(26 * alpha, 5, args.fine, iron=True)
    if args.more:
        grid = [mp.zero, alpha, 26 * alpha, mp.mpf("0.7"), mp.mpf("0.96")]
        for model in ("debye", "shell"):
            previous = None
            for z in grid:
                values = (
                    fe
                    if model == "debye" and z == 26 * alpha
                    else verify(z, 4, args.fine, model)
                )
                if previous is not None:
                    for kn in values.keys() & previous.keys():
                        assert values[kn] < previous[kn], (model, z, kn)
                previous = values
                if z == mp.mpf("0.7") and model == "shell":
                    print("second shell, unscaled radii")
                    print([float(values[kn] / z) for kn in members(2)])


if __name__ == "__main__":
    main()
