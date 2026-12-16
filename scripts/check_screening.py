"""Independent checks for paper/screening.tex. Requires NumPy, SciPy and mpmath.

The exact bounds are in Lean. This script reconstructs the rational
certificate from a series, checks a different analytic representation
of the UV problem, and integrates the nonlinear problem two ways.
The Planck energy and the low-energy coupling are inputs. Lepton
masses enter the inverse comparison only.
"""
from fractions import Fraction as Q
from math import exp, isclose, log, log1p, pi, sqrt

import mpmath as mp
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from check_gap import INVERSE_ALPHA, MASSES, PLANCK, check_inputs

C = Q(9, 4)
LOW, HIGH = 4.71348682572, 4.713486828


def pade(n):
    """Match z(w) = sum a[k]/w**k through k = 2n, normalizing Q to monic."""
    a = [0, C]

    def squared(k):
        return sum(a[i]*a[k-i] for i in range(1, k))

    for k in range(2, 2*n+1):
        a.append((2-k)*a[k-1]+squared(k)-squared(k-1))
    rows = [[a[k-i] for i in range(1, n+1)] + [-a[k]]
            for k in range(n+1, 2*n+1)]
    for k in range(n):
        pivot = next(r for r in range(k, n) if rows[r][k])
        rows[k], rows[pivot] = rows[pivot], rows[k]
        rows[k] = [e / rows[k][k] for e in rows[k]]
        for r in range(n):
            if k != r:
                rows[r] = [x-rows[r][k]*y for x, y in zip(rows[r], rows[k])]
    q = [Q(1)] + [row[-1] for row in rows]
    p = [sum(a[k-j]*q[j] for j in range(k)) for k in range(1, n+1)]
    # Ascending powers of w, with exact rational coefficients.
    return p[::-1], q[::-1]


def certificate():
    p, q = pade(11)
    defect = [Q(0)] * 23
    # c Q² - (w-1)P(Q-P) + w(P'Q - PQ')
    for i, x in enumerate(q):
        for j, y in enumerate(q):
            defect[i+j] += C*x*y
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            defect[i+j] += (1+i-j)*x*y
            defect[i+j+1] -= x*y
        for j, y in enumerate(p):
            defect[i+j] -= x*y
            defect[i+j+1] += x*y
    assert defect[0] == -Q(381314864959386235730775, 70368744177664)
    assert not any(defect[1:])

    def crosses(w):
        return sum(x*w**i for i, x in enumerate(p))-sum(x*w**i for i, x in enumerate(q))

    assert crosses(Q("4.71348682647")) > 0 > crosses(Q("4.7134868265"))
    print("Exact rational defect", defect[0])


def uv_reference():
    """Numerical root of the Tricomi solution when f = h = 1.

    This is an independent check of the UV calculation. Lean proves
    the corresponding nonlinear limit using real integrals directly.
    """
    with mp.workdps(50):
        c = mp.mpf(9)/4
        k = (1+mp.sqrt(1+4*c))/2
        a = k-c

        def boundary(w):
            return ((w-k-c)*mp.hyperu(a, 2*k, w)
                    + w*a*mp.hyperu(a+1, 2*k+1, w))

        w = mp.findroot(boundary, (4.7, 4.8))
        alpha = 3*mp.pi/w
        assert abs(boundary(w)) < mp.mpf("1e-40") and LOW < w < HIGH
        assert 1.9995341675 < alpha < 1.9995341685
        print(f"UV reference     w = {float(w):.12f}, 3 pi/w = {float(alpha):.12f}")
        assert abs(mp.hyperu(a-1, 2*k, w)) < mp.mpf("1e-40")
        # Evaluate the actual integral in Lean, bypassing hyperu (t = y**4).
        p, q = k-mp.mpf("1.25"), k+mp.mpf("0.25")

        def moment(p):
            return mp.quad(lambda y: 4*y**(4*p-1)*(1+y**4)**q*mp.exp(-w*y**4),
                           [0, 1, mp.inf])

        f = moment(p)
        g = (w-q-1)*f+w*moment(p+1)
        assert abs((w-2*c)*g-c*(c-2)*f) < mp.mpf("1e-38")

        # Independent finite IR test. Combine the two Kummer solutions
        # to make the integrated variable vanish at a finite upper w.
        ir = mp.mpf(20)
        scale = mp.hyperu(a, 2*k, ir)/mp.hyp1f1(a, 2*k, ir)

        def integrated(x):
            return x**k*(mp.hyperu(a, 2*k, x)-scale*mp.hyp1f1(a, 2*k, x))

        def mass(x):
            return integrated(x)-mp.diff(integrated, x)

        def uv(x):
            return mass(x)+x/(1-x)*mp.diff(mass, x)

        finite = mp.findroot(uv, (4.6, 4.8))
        assert abs(uv(finite)) < mp.mpf("1e-35")
        assert abs(mp.diff(mass, ir)) < mp.mpf("1e-35")
        for x in (finite, mp.mpf(8), ir):
            defect = (mp.diff(mass, x, 2)+(2/x-x/(x-1))*mp.diff(mass, x)
                      + c*(1/x-1/x**2)*mass(x))
            assert abs(defect) < mp.mpf("1e-35")
        print(f"Finite linear test, w_IR = 20, w_UV = {float(finite):.12f}")

        # Two-species linear test only. The nonlinear theorem uses one.
        c2 = c/2
        k2 = (1+mp.sqrt(1+4*c2))/2
        w2 = mp.findroot(lambda x: mp.hyperu(k2-c2-1, 2*k2, x), 1.7)
        alpha2 = 3*mp.pi/(2*w2)
        assert 2.752325 < alpha2 < 2.752335  # Bloch, hep-ph/0208074, p. 136
        print(f"Two species, linear comparison {float(alpha2):.12f}")
        return float(w)


def massive_tail(t):
    """Massive shift, slope and exp(t)*(1-slope), exact form for t >= 0."""
    assert t >= 0
    r = exp(-t)
    g = sqrt(1+4*r)
    ell = t+2*log1p((g-1)/2)
    loss = 6*(1-2*r*ell/g)
    return -5/3+4*r+(1-2*r)*g*ell, 1-r*loss, loss


def check_tail():
    """Cross-check the closed form against the defining integral."""
    with mp.workdps(40):
        for t in (0, 1, 4, 8, 14, 30):
            r = mp.exp(-t)
            path = [0, mp.mpf('0.5')]

            def integrate(f):
                return mp.quad(lambda y: 12*y*(1-y)*f(y*(1-y)), path)

            phi = integrate(lambda v: mp.log1p(v/r))
            loss = integrate(lambda v: 1/(v+r))
            expected = (phi, 1-r*loss, loss)
            assert all(isclose(x, y, abs_tol=5e-14, rel_tol=1e-14)
                       for x, y in zip(expected, massive_tail(t), strict=True))


def threshold(mode, order):
    """Return the shift and slope, avoiding overflow even at t > 1200."""
    if mode == "log":
        def regulated(t):
            if t < 0:
                return log1p(exp(t)), exp(t)/(1+exp(t))
            return t+log1p(exp(-t)), 1/(1+exp(-t))
        return regulated
    if mode == "step":
        return lambda t: (max(0., t), float(t >= 0))
    assert mode == "massive"
    nodes, weights = np.polynomial.legendre.leggauss(order)
    v = (1-nodes*nodes)/4
    density = 3*weights*v
    assert abs(density.sum()-1) < 2e-13

    def massive(t):
        if t >= 0:
            return massive_tail(t)[:2]
        b = v*exp(t)
        return density @ np.log1p(b), density @ (b/(1+b))

    return massive


def shoot(multiplier, mode, direct, crossing=False):
    """Stop when the UV source vanishes. No measured lepton mass is passed in.

    The direct scheme evolves M and J/x. The second scheme evolves
    log M and z = a J/(x M). In both, t = log x. The sharp case
    has separate left and right equations at zero.
    """
    s = 3*pi*INVERSE_ALPHA/multiplier
    shift = threshold(mode, 160 if direct else 96)
    offset = 5/3 if mode == "massive" else 0.
    c = float(C)
    start = -34 if direct else -38
    opts = dict(method="DOP853", rtol=5e-13 if direct else 3e-12,
                atol=1e-23 if direct else 1e-14, max_step=2 if direct else 1.25)

    def rhs(t, state, left=False):
        x, y = state
        phi, h = (0., 0.) if left and mode == "step" else shift(t)
        w = s-phi
        assert w > 1
        a = c/w
        if direct:
            f = 1/(1+exp(-t)*x*x)
            return -a*(1-h/w)*y, f*x-y
        f = 1/(1+exp(2*x-t))
        return -(1-h/w)*y, a*f-(1-h/w)*y*(1-y)

    def initial(m):
        y = (exp(m), 0.) if direct else (m, 0.)
        left = solve_ivp(lambda t, u: rhs(t, u, True), (start, 0.), y, **opts)
        assert left.success
        return left.y[:, -1]

    m = brentq(lambda p: initial(p)[0]-float(direct), 0., 0.1) if crossing else 0.

    def event(t, state):
        x, y = state
        return x-c*y/(s-shift(t)[0]) if direct else 1-y

    event.terminal = True
    result = solve_ivp(rhs, (0., s+offset-4), initial(m), events=event, **opts)
    assert result.success and len(result.t_events[0]) == 1
    t = result.t_events[0][0]
    w = s-shift(t)[0]
    assert t > 86 and LOW < w < HIGH
    assert LOW < s+offset-t < HIGH+1e-12
    return t, w, PLANCK*exp(-t/2)


def main():
    certificate()
    check_tail()
    root = uv_reference()
    print("N    threshold            T               mass/MeV")
    for n in (1, 11, 12, 13):
        masses = {}
        for mode in ("log", "step", "massive"):
            # Check M(0) = 1 both ways. Also normalize at M(1) = 1 for N = 12.
            checks = [shoot(n, mode, direct) for direct in (True, False)]
            if n == 12:
                checks.extend(shoot(n, mode, direct, True) for direct in (True, False))
            t, _, mass = checks[0]
            assert all(abs(w-root) < 3e-10 and abs(u-t) < 3e-10
                       and isclose(m, mass, rel_tol=2e-10) for u, w, m in checks), checks
            masses[mode] = mass
            print(f"{n:<4} {mode:10s} {t:16.9f}    {mass:.10g}")
        assert 0.4345981 < masses["massive"]/masses["log"] < 0.4345983
        if n == 1:
            assert max(masses.values()) < 1e-257
        if n == 12:
            assert 0.54841 < masses["log"] < 0.54843
            assert 0.23833 < masses["massive"] < 0.23836
    check_inputs()
    print("Inverse test       log      massive")
    for m, lo in zip(MASSES, (11, 13, 14), strict=True):
        t = 2*log(PLANCK/m)
        fit = [3*pi*INVERSE_ALPHA/(t+root-offset) for offset in (0., 5/3)]
        assert lo < fit[0] < lo+1
        assert lo+(lo == 11) < fit[1] < lo+1+(lo == 11)
        print(f"{m:12.6g}  {fit[0]:10.6f}  {fit[1]:10.6f}")
    assert 300*87**7*exp(-86) < 1e-21
    print("Numerical checks passed. The rigorous error bounds are in Lean.")


if __name__ == "__main__":
    main()
