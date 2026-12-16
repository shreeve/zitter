"""Diagnostics for the two vacuum-polarization chain papers.

Run with Python 3, NumPy, mpmath and SciPy. Inputs are central values, not
interval endpoints. None of these floating-point tests is used by Lean.
The direct spacelike integral is always the simpler route for this example.
"""

from argparse import ArgumentParser
from functools import cache
from math import exp, fsum, log, pi, tan

import numpy as np
from mpmath import mp
from scipy.optimize import brentq, least_squares

R = 137.035999206
LEPTONS = (1.0, 0.00483633170**2, 0.000287585**2)
ELECTRON = LEPTONS[:1]


@cache
def rule(order):
    points, weights = np.polynomial.legendre.leggauss(order)
    return (points + 1) / 2, weights / 2


def panels(edges, order, smooth=False):
    z, w = rule(order)
    if smooth:
        w = w * (pi / 2) * np.sin(pi * z)
        z = np.sin(pi * z / 2) ** 2
    a = np.asarray(edges[:-1])
    d = np.diff(edges)
    t = a[:, None] + d[:, None] * z
    return t.ravel(), (d[:, None] * w).ravel()


@cache
def spacelike(masses, order):
    """Logarithms of the terms from the original Feynman parameter integral."""
    z, w = rule(order)
    v = z**4 / 2  # use v <-> 1-v to resolve both endpoints
    b = v * (1 - v)
    weights = 24 * b * w * z**3
    edges = [
        0,
        0.2,
        1,
        3,
        6,
        12,
        20,
        24,
        35,
        60,
        100,
        180,
        300,
        400,
        450,
        630,
        1000,
        1300,
        1600,
        2200,
        4000,
    ]
    t, wt = panels(edges, order)
    lx = t + 2 * np.log(-np.expm1(-t))
    density = sum(np.logaddexp(0, lx[:, None] + np.log(b * d)) @ weights for d in masses) / (
        3 * pi * R
    )
    base = np.log(wt) - 2 * t - log(pi * R)
    log_density = np.log(density)

    def log_term(n):
        return np.logaddexp.reduce(base + n * log_density)

    k = int(6 * pi * R / len(masses))
    left = exp(log_term(k) - log_term(k - 1))
    right = exp(log_term(k + 1) - log_term(k))
    assert left < 1 < right
    if masses == ELECTRON:
        assert k == 2583
    values = [exp(log_term(n)) for n in range(6)]
    np.testing.assert_allclose(values[0], 1 / (2 * pi * R), rtol=2e-13)
    if masses == ELECTRON:
        # The second coefficient is also given in Phys. Rev. D 101, 116008 (2020).
        a = 119 / 36 - pi**2 / 3
        b = float(8 * mp.zeta(3) / 3 - 4 * mp.pi**2 / 135 - mp.mpf(943) / 324)
        np.testing.assert_allclose(
            [values[1], values[2]], [a / (pi * R) ** 2, b / (pi * R) ** 3], rtol=2e-12
        )
    tail = fsum(exp(log_term(n)) for n in range(5, k + 1))
    partial = sum(density**j for j in range(5))
    cuts = []
    for limit in (24, 100, 400):
        here = t < limit
        q = density[here]
        assert np.max(q) < 1
        # Subtract the five uncut orders without losing digits.
        cuts.append(np.exp(base[here]) @ (q**5 / (1 - q)) - np.exp(base[~here]) @ partial[~here])
    if masses == LEPTONS:
        assert k == 861 and 5.09e-20 < values[5] < 5.93e-20
        assert all(5e-20 < y < 6e-20 for y in [tail, *cuts])
    return np.array([k, left, right, log_term(k) / log(10), *values, tail, *cuts])


def orders_check():
    for masses in (ELECTRON, LEPTONS):
        a = spacelike(masses, 96)
        b = spacelike(masses, 144)
        np.testing.assert_allclose(a, b, rtol=3e-10)
        print(
            f"{len(masses)} species: minimum at {int(b[0])}, "
            f"neighbors {b[1]:.11f} {b[2]:.11f}, log10 minimum {b[3]:.7f}"
        )
        if masses == LEPTONS:
            print(f"  sixth order {b[9]:.13g}, orders 6 to 862 {b[10]:.13g}")
            print("  cutoff minus first five, T=24,100,400:", *(f"{y:.13g}" for y in b[11:]))


# In the spectral checks we remove a common (alpha/(3*pi))**m.
def inactive_coefficients(count):
    # 6 * 4**k * beta(k+2,k+2) / k from the log expansion, k >= 1.
    coeff = [0.0, 4 / 5]
    for k in range(1, count):
        coeff.append(coeff[-1] * (2 * k * (k + 2)) / ((2 * k + 5) * (k + 1)))
    return coeff


INACTIVE = inactive_coefficients(55)


def boundary(t, masses=LEPTONS):
    """Real and imaginary/pi parts at v=exp(-t)/4, including thresholds."""
    t = np.asarray(t, dtype=float)
    h = np.zeros_like(t)
    rho = np.zeros_like(t)
    for d in masses:
        y = t + log(d)
        active = y >= 0
        a = y[active]
        z = np.sqrt(-np.expm1(-a))
        f = z * (3 - z * z) / 2
        rho[active] += f
        h[active] += -np.exp(-a) - 5 / 3 + f * (2 * np.log1p(z) + a)
        near = (y < 0) & (y > -log(2))
        s = np.sqrt(np.expm1(-y[near]))
        h[near] += -s * s - 8 / 3 + (s * s + 3) * s * np.arctan(1 / s)
        far = y <= -log(2)
        h[far] -= np.polynomial.polynomial.polyval(np.exp(y[far]), INACTIVE)
    return h, rho


def phase_ratio(t, masses=LEPTONS):
    h, f = boundary(t, masses)
    return h / f


@cache
def reference(x, masses):
    """Positive spacelike reference, independently of the boundary value."""
    with mp.workdps(52):
        return mp.quad(
            lambda y: 6 * y * (1 - y) * sum(mp.log1p(d * mp.mpf(x) * y * (1 - y)) for d in masses),
            [0, 1],
        )


@cache
def grid(masses):
    t = np.unique(np.r_[np.linspace(1e-12, 28.0, 22001), -np.log(masses[1:]), 260.0])
    return t, phase_ratio(t, masses)


@cache
def crossings(m, masses=LEPTONS):
    """Bracket every detected level crossing, in increasing t (decreasing v)."""
    t, ratios = grid(masses)
    out = []
    for j in range(1, m):
        target = pi / tan(pi * j / m)
        indices = np.flatnonzero(np.diff(ratios >= target))
        roots = [
            brentq(
                lambda y, level=target: phase_ratio(y, masses) - level, t[i], t[i + 1], xtol=1e-16
            )
            for i in indices
        ]
        assert len(roots) % 2 == 1
        out.append(roots)
    return out[::-1]


def density(t, m, masses):
    h, rho = boundary(t, masses)
    return ((h + 1j * pi * rho) ** m).imag / pi


def table_limits(m, masses):
    return [
        0.0,
        *(-np.log(masses[1:])),
        1.0,
        4.0,
        8.0,
        15.0,
        22.0,
        32.0,
        52.0,
        78.0,
        110.0,
        max(120.0, m + 110.0),
    ]


def signed_check(m, x, masses, roots, order):
    """Compare signed, minimax and root-based weights on identical nodes."""
    cut = [p for level in crossings(m, masses) for p in level]
    edges = sorted({*table_limits(m, masses), *roots, *cut})
    t, w = panels(edges, order, smooth=True)
    v = np.exp(-t) / 4
    ref = float(reference(x, masses)) ** m
    a = w * v * density(t, m, masses) / (v + 1 / x)
    cheb = np.polynomial.chebyshev.Chebyshev.basis(m - 1)
    b = a * cheb(1 - 8 * v) / cheb(1 + 8 / x)
    c = a.copy()
    for r in np.exp(-np.asarray(roots)) / 4:
        c *= (r - v) / (r + 1 / x)
    data = np.array([(abs(fsum(q) / ref - 1), abs(q).sum() / ref) for q in (a, b, c)])
    assert data[2, 0] < 2e-11 and data[0, 1] >= cheb(1 + 8 / x) * data[1, 1] * (1 - 1e-12)
    return data


def missed_parts(roots, cut, m, masses, order=32):
    # Both signs agree at infinity and at zero. Only intervals bounded
    # by successive unmatched roots matter for the optimality equations.
    t = np.sort(np.r_[roots, cut])
    out = []
    for a, b in zip(t[::2], t[1::2]):
        if b > a:
            edges = sorted([a, b, *(r for r in -np.log(masses) if a < r < b)])
            y, wt = panels(edges, order, smooth=True)
            out.append((y, wt))
    if not out:
        return np.empty(0), np.empty(0)
    y = np.concatenate([z for z, _ in out])
    v = np.exp(-y) / 4
    return v, -2 * np.concatenate([w for _, w in out]) * v * density(y, m, masses)


def fit(m, masses, order=40):
    """Locate candidate optimal roots using the orthogonality conditions.

    Each root is represented by t=-log(4*v). The residual integrates the
    difference between the new signed test density and the original jump.
    The known zero moments remove all panels on which their signs agree.
    The solve is scaled by the initial residual and a quadratic estimate
    of the root displacement. Used for m=1 to 13 at the stated masses.
    """
    levels = crossings(m, masses)
    cut = np.array([r for group in levels for r in group])
    n = m - 1
    start = np.array([r[0] for r in levels])
    if cut.size == n:
        return start
    v0 = np.exp(-start) / 4

    def residual(roots):
        v, d = missed_parts(roots, cut, m, masses, order)
        # Test against a Lagrange basis of degree < n.
        return np.array(
            [
                np.prod((v[:, None] - r) / (u - r), axis=1) @ d
                for i, u in enumerate(v0)
                for r in [np.delete(v0, i)]
            ]
        )

    b = residual(start)

    def derivative(roots):
        v = np.exp(-roots) / 4
        den = 2 * (-1) ** np.arange(n, 0, -1) * v * abs(density(roots, m, masses))
        return np.array(
            [
                np.prod((v[:, None] - r) / (u - r), axis=1) * den
                for i, u in enumerate(v0)
                for r in [np.delete(v0, i)]
            ]
        )

    # The first derivative at each initial zero vanishes.
    diag = np.diag(derivative(start + 1e-5)) / 1e-5
    q = -2 * b / diag
    dx = np.sign(q) * np.sqrt(abs(q))
    sol = least_squares(
        lambda t: residual(start + dx * t) / abs(b),
        np.ones(n),
        jac=lambda t: derivative(start + dx * t) * dx[None, :] / abs(b[:, None]),
        gtol=1e-14,
        ftol=1e-14,
        xtol=1e-14,
        max_nfev=200,
    )
    roots = start + dx * sol.x
    assert sol.success and max(abs(sol.fun)) < 2e-9
    assert np.all(np.diff(roots) > 0) and roots[0] > 0
    return roots


def static_check(m, masses, roots, order):
    """Fold the signed spectrum with the actual magnetic kernel."""
    cut = [p for level in crossings(m, masses) for p in level]
    edges = sorted({*table_limits(m, masses), *roots, *cut})
    t, w = panels(edges, order, smooth=True)
    v = np.exp(-t) / 4
    a = w * v * density(t, m, masses)
    # r = 1-exp(-y). Quadrature independent of the spectral variable.
    y, wy = panels([0, 1, 3, 6, 10, 15, 21, 30, 50, 85], order)
    inv_x = np.exp(-y) / np.expm1(-y) ** 2
    row = wy * np.exp(-2 * y)
    den = inv_x[:, None] + v
    b = (row @ (1 / den)) * a
    p = np.ones_like(v)
    norm = np.ones_like(y)
    for u in np.exp(-np.asarray(roots)) / 4:
        p *= u - v
        norm *= u + inv_x
    c = ((row / norm) @ (1 / den)) * a * p
    # Independent spacelike fold by Feynman parameters.
    z, wz = rule(2 * order)
    u = z**4 / 2
    q = u * (1 - u)
    ref = row @ (sum(np.log1p(d * q / inv_x[:, None]) @ (24 * q * wz * z**3) for d in masses) ** m)
    # On this discrete rule, repair the signed test density so its
    # first m-1 moments vanish. Its absolute value is then rescaled
    # down to the original absolute spectrum. The resulting bound
    # is a numerical cross-check only, not a certified real interval.
    if m == 1:
        lower = 1.0
    else:
        basis = np.polynomial.chebyshev.chebvander(1 - 8 * v, m - 2)
        design = basis * np.sqrt(abs(a))[:, None]
        orth, tri = np.linalg.qr(design, mode="reduced")
        target = np.sign(p) * np.sqrt(abs(a))
        coeff = np.linalg.solve(tri, orth.T @ target)
        dual = (np.sign(p) - basis @ coeff) / (1 + abs(coeff).sum())
        lower = (abs(b) @ dual) / ref
    return np.array(
        [
            abs(b).sum() / ref,
            abs(c).sum() / ref,
            abs(fsum(b) / ref - 1),
            abs(fsum(c) / ref - 1),
            ref / (pi * R) / (3 * pi * R) ** m,
            lower,
        ]
    )


def high_order_check(m, order):
    """Electron-only stress test. Evaluate the aligned integral in log scale."""
    masses, x = ELECTRON, 0.01
    roots = np.array([r[0] for r in crossings(m, masses)])
    edges = sorted({*table_limits(m, masses), *roots})
    t, w = panels(edges, order, smooth=True)
    v = np.exp(-t) / 4
    h, rho = boundary(t, masses)
    c = h + 1j * pi * rho
    # Form the ratio to the positive reference before exponentiation.
    logs = (
        np.log(w * v / pi)
        - np.log(v + 1 / x)
        + m * (np.log(abs(c)) - float(mp.log(reference(x, masses))))
    )
    sign = np.sin(m * np.angle(c))
    for b in np.exp(-roots) / 4:
        logs += np.log(abs(b - v) / (b + 1 / x))
        sign *= np.sign(b - v)
    assert np.all(sign >= 0)
    error = abs(fsum(np.exp(logs) * sign) - 1)
    assert error < 2e-11
    return error


def phase_check():
    # An independent level scan, not a proof about arbitrarily large m.
    _, r = grid(LEPTONS)
    good = [
        m
        for m in range(1, 121)
        if all(np.count_nonzero(np.diff(r >= pi / tan(j * pi / m))) == 1 for j in range(1, m))
    ]
    assert good == [1, 2, 3, 4, 5, 11]
    print("Powers with no extra crossings through 120:", *good)
    samples = np.array([4.2e-6, 1e-5, 1.4e-8, 3.2e-8])
    ratio = phase_ratio(-np.log(4 * samples))
    print("Four phase witnesses:", *(f"{r:.6f}" for r in ratio))
    assert ratio[0] < 5.4 and ratio[1] > 8.67 and ratio[2] < 9 and ratio[3] > 9.72
    for m in (5, 20, 50, 100, 200):
        e = high_order_check(m, 64)
        print(f"  one species, m={m:3d}: relative error {e:.2g} at x=0.01")


def phase_plot():
    """Reproduce the data path used by the TikZ figure in dispersion.tex."""
    knots = -np.log10(LEPTONS[1:])
    x = np.linspace(1.6, 9.8, 8001)
    x = np.unique(
        np.r_[x, knots, *(k + s * np.geomspace(1e-10, 0.08, 60) for k in knots for s in (-1, 1))]
    )
    y = phase_ratio(x * log(10))

    # On the sampled mesh, retain enough vertices for a vertical error below 0.002.
    def simplify(i, j):
        line = y[i] + (x[i : j + 1] - x[i]) * (y[j] - y[i]) / (x[j] - x[i])
        residual = abs(y[i : j + 1] - line)
        if residual.max() < 0.002:
            return [i]
        k = i + int(np.argmax(residual))
        return simplify(i, k) + simplify(k, j)

    indices = simplify(0, len(x) - 1) + [len(x) - 1]
    pairs = [f"({x[i]:.7f},{y[i]:.5f})" for i in indices]
    return "\n".join(" ".join(pairs[i : i + 4]) for i in range(0, len(pairs), 4)) + "\n"


def kernel_check():
    print("m | raw static | reweighted | dual test | anomaly contribution")
    for m in range(1, 14):
        roots = fit(m, LEPTONS, 48)
        a = static_check(m, LEPTONS, roots, 48)
        b = static_check(m, LEPTONS, roots, 80)
        np.testing.assert_allclose(a[[0, 1, 4]], b[[0, 1, 4]], rtol=3e-10)
        assert b[2] < 1e-7 and b[3] < 2e-11 and b[1] >= 1 - 2e-11
        assert abs(b[5] - b[1]) < 5e-8  # candidate and discrete dual value
        if m <= 5:
            np.testing.assert_allclose(b[4], spacelike(LEPTONS, 144)[4 + m], rtol=2e-11)
        if m <= 5 or m == 11:
            assert abs(b[1] - 1) < 2e-11
        else:
            assert b[1] > 1
        print(f"{m:2d} {b[0]:13.6g} {b[1]:13.9f} {b[5]:13.9f} {b[4]:17.10g}")
        if m in (5, 6, 11):
            for x in (0.01, 1.0):
                result = signed_check(m, x, LEPTONS, roots, 70)
                print(f"   x={x:.2f}    direct, Chebyshev, roots")
                for j, title in enumerate(("relative error", "condition")):
                    print(f"   {title:>14s} " + " ".join(f"{v:.7g}" for v in result[:, j]))


def weights(m):
    """Return the reusable polynomial in factored form at the benchmark masses."""
    roots = fit(m, LEPTONS, 48)
    result = static_check(m, LEPTONS, roots, 80)
    assert result[3] < 2e-11 and abs(result[5] - result[1]) < 5e-8
    print(f"# m={m}, n={m - 1}, central inputs, floating-point estimates")
    print("# p(v) = product of (b_j - v), w(v,x) = p(v)/p(-1/x)")
    print(f"# static condition: raw {result[0]:.12g}, candidate {result[1]:.12g}")
    print(f"# discrete dual test {result[5]:.12g}, contribution {result[4]:.12g}")
    print("j,b_j")
    for j, root in enumerate(np.exp(-roots) / 4, start=1):
        print(f"{j},{root:.17g}")


def main():
    parser = ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument(
        "--weights",
        type=int,
        choices=range(1, 14),
        metavar="M",
        help="print the three-lepton polynomial roots at power M (1..13)",
    )
    output.add_argument(
        "--plot", action="store_true", help="print the central-value TikZ coordinates and exit"
    )
    args = parser.parse_args()
    if args.weights is not None:
        weights(args.weights)
        return
    if args.plot:
        print(phase_plot(), end="")
        return
    orders_check()
    phase_check()
    kernel_check()


if __name__ == "__main__":
    main()
