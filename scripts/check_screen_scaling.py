"""High-precision check of the small endpoint difference for log screening.

The first check advances the nonlinear mass M, moment A = J/x and coupling itself with
Taylor series, without using the determinant equation or its asymptotic
formula. Decimal arithmetic resolves d - w(T) beyond double precision.
Separate checks use the bare coupling and second-order equation of
Roberts and Williams and a weighted determinant for three threshold laws.
Use NumPy, SciPy and mpmath. Neither method supplies intervals to Lean.
"""
from decimal import Decimal as D, localcontext
from math import exp, isclose

import mpmath as mp
from scipy.integrate import solve_ivp

from check_screening import massive_tail, threshold

C = D('2.25')


def mul(a, b, n):
    """Coefficient n of a product, assuming both jets extend through n."""
    # The index-n term is absent in q when solving the quotient recurrence.
    return sum((x*y for x, y in zip(a, reversed(b[:n+1]))), D(0))


def quotient(q, numerator, denominator, n):
    q.append((numerator-mul(q, denominator, n))/denominator[0])


def evaluate(a, t):
    v = D(0)
    for u in reversed(a):
        v = v*t+u
    return v


def origin(s, order):
    """Regular x-series at M(0)=1. Integrate the flux term by term."""
    m, j, w, h = [D(1)], [], [s], [D(0)]
    den, u, uh, weight = [], [], [], []
    q = []
    for n in range(order):
        den.append(mul(m, m, n)+int(n == 1))
        quotient(q, m[n], den, n)
        j.append(q[n]/(n+2))
        quotient(u, D(int(n == 0)), w, n)
        uh.append(mul(u, h, n))
        weight.append(C*(u[n]-mul(u, uh, n)))
        m.append(-mul(weight, j, n)/(n+1))
        h.append(D((-1)**n))
        w.append(-h[-1]/(n+1))
    x = D(-3).exp()
    return evaluate(m, x), x*evaluate(j, x)


def advance(s, t, mass, moment, dt, order):
    """Taylor step in t = log x, with regulator x/(1+x)."""
    x = t.exp()
    m, a = [mass], [moment]
    h, w, v = [x/(1+x)], [s-(1+x).ln()], [1/x]
    den, sq, q, u, uh, weight = [], [], [], [], [], []
    for n in range(order):
        sq.append(mul(m, m, n))
        den.append(mul(v, sq, n)+int(n == 0))
        quotient(q, m[n], den, n)
        quotient(u, D(int(n == 0)), w, n)
        uh.append(mul(u, h, n))
        weight.append(C*(u[n]-mul(u, uh, n)))
        m.append(-mul(weight, a, n)/(n+1))
        a.append((q[n]-a[n])/(n+1))
        v.append(-v[n]/(n+1))
        w.append(-h[n]/(n+1))
        h.append((h[n]-mul(h, h, n))/(n+1))
    return evaluate(m, dt), evaluate(a, dt)


def direct(s, d, precision, order, step):
    """Find the zero of Y=M-cA/w by Newton iteration, Y'=-cfM/w."""
    with localcontext() as ctx:
        ctx.prec = precision
        t = D(-3)
        m, a = origin(s, order)
        while t+step < s-5:
            m, a = advance(s, t, m, a, step, order)
            t += step
        dt = D('0.3')
        for _ in range(9):
            y, z = advance(s, t, m, a, dt, order)
            u = t+dt
            x = u.exp()
            w = s-(1+x).ln()
            err = (w*y-C*z)*(1+y*y/x)/(C*y)
            if abs(err) < D(10)**(6-precision):
                delta = d-w
                return u, delta, delta*x/u**D('5.5')
            dt += err
        raise ArithmeticError("The upper source did not reach zero")


def reference(dps):
    with mp.workdps(dps):
        k = (1+mp.sqrt(10))/2
        a = k-mp.mpf(9)/4
        d = mp.findroot(lambda w: mp.hyperu(a-1, 2*k, w), (4.7, 4.8))
        mass = mp.mpf(9)/4*d**(k-1)*mp.hyperu(a, 2*k, d)
        return D(str(d)), D(str(1/(10*mass**2))), D(str(3*mp.pi*mp.mpf("137.035999177")/12))


def linear_shift(t, extra=38):
    """Fixed T = r-l. Solve the finite Kummer determinant, independently of F."""
    with mp.workdps(int(float(t)/2)+extra):
        t = mp.mpf(str(t))
        k = (1+mp.sqrt(10))/2
        c = mp.mpf(9)/4
        a, b = k-c, 2*k

        def u(w):
            return mp.hyperu(a-1, b, w)

        def determinant_at(w):
            r = w+t
            m = ((w-k-c)*mp.hyp1f1(a, b, w)
                 - w*(a/b)*mp.hyp1f1(a+1, b+1, w))
            return u(w)-m*mp.hyperu(a, b, r)/mp.hyp1f1(a, b, r)

        d = mp.findroot(u, (4.7, 4.8))
        l = mp.findroot(determinant_at, (4.7, 4.8))
        delta = d-l
        assert 0 < delta and abs(determinant_at(l)) < delta*mp.mpf('1e-23')
        return D(str(delta)), D(str(delta*mp.exp(t)/t**mp.mpf("4.5")))


def reference_pair(w):
    """Tricomi pair divided by Gamma(p), so both have leading coefficient 1."""
    with mp.workdps(45):
        k = (1+mp.sqrt(10))/2
        a = k-mp.mpf(9)/4
        w = mp.mpf(w)
        y = w**k*mp.hyperu(a, 2*k, w)
        mass = y*(1-k/w)+w**k*a*mp.hyperu(a+1, 2*k+1, w)
        return float(mass), float(y)


def determinant(s, mode, d):
    """Resolve the difference without subtracting two nearby endpoints.

    Use the exact secant of the linear residual evaluated at the numerical
    endpoint with extra precision. The determinant itself uses doubles.
    For t >= 0 use the closed form of the massive integral to evaluate
    exp(t)*(1-h) directly, even when 1-h underflows.
    """
    raw = threshold(mode, 96)
    c = float(C)
    opts = dict(method="DOP853", rtol=5e-13, atol=1e-20, max_step=2.)

    def slope(t, left):
        if mode == "step":
            return (0., 0., 0.) if left else (t, 1., 0.)
        if mode == "log" or left:
            shift, h = raw(t)
            return shift, h, h  # The third value is unused on the left.
        return massive_tail(t)

    def rhs(t, state):
        m, a = state[:2]
        shift, h, loss = slope(t, len(state) == 2)
        w = s-shift
        f = 1/(1+exp(-t)*m*m)
        derivatives = [-c*(w-h)*a/w**2, f*m-a]
        if len(state) > 2:
            j, b = state[2:4]
            derivatives += [-c*h*(w-1)*b/w**2, h*(j-b),
                            f*m**3*j, loss*(m*(b-j)-c*a*b/w)]
        return derivatives

    def boundary(t, state):
        return state[0]-c*state[1]/(s-slope(t, False)[0])

    boundary.terminal = True
    initial = solve_ivp(rhs, (-38., 0.), [1., 0.], **opts)
    assert initial.success
    m, a = initial.y[:, -1]
    j, b = reference_pair(s-slope(0., False)[0])
    start = [m, a, j, b, m*b-a*j, 0.]
    result = solve_ivp(rhs, (0., s-2.), start, events=boundary, **opts)
    assert result.success and len(result.t_events[0]) == 1
    t = result.t[-1]
    m, _, j, _, integral, drift = result.y[:, -1]
    w = s-slope(t, False)[0]
    assert abs(j-reference_pair(w)[0]) < 1e-8
    with mp.workdps(60):
        k = (1+mp.sqrt(10))/2
        z = mp.mpf(float(w))
        # Residual R(w) = w^k U(k-c-1, 2k, w)/c.
        root = mp.mpf(str(d))
        secant = z**k*mp.hyperu(k-c-1, 2*k, z)/(c*(z-root))
        assert abs(z-root) > mp.mpf('1e-35')
    return t, (integral+drift)/(m*float(secant)*t**5.5)


def input_correction(s, t, scaled, mode):
    """exp(s)*(T - (s+offset-d))/s**5.5, without subtracting nearby T.

    exp(t) times the tail of the shift differs from 1 (log) or 6
    (massive) by less than 1e-35 at these t > 100. For the massive
    integral this follows by bounding u-log(1+u) by u*min(1,u)
    and integrating, with u=exp(-t)/(y*(1-y)).
    """
    assert t > 100
    tail = 1 if mode == "log" else 6
    return exp(s-t)*(scaled*(t/s)**5.5-tail/s**5.5)


def review_equation(s):
    """Roberts and Williams (4.14)-(4.16), Nf=1, regulator B(0)=1.

    Solve their second-order equation directly in t. The second variable
    is dB/dt. No integrated mass, large-T law or fitted cutoff is used.
    """
    shift = threshold("log", 0)

    def rhs(t, state):
        b, y = state
        phi, h = shift(t)
        # W, its first and second log derivatives
        u, v, z = s-phi, -h, -h*(1-h)
        coeff = 1+(u+v)/u*(1+v/(u+v)-u*(v+z)/(u+v)**2)
        weight = 2.25*(u+v)/u**2
        return y, -(coeff-1)*y-weight*b/(1+exp(-t)*b*b)

    def uv(t, state):
        phi, h = shift(t)
        return (s-phi-h)*state[0]+(s-phi)*state[1]

    uv.terminal = True
    result = solve_ivp(rhs, (-38., s-3.), [1., 0.], events=uv, method="DOP853",
                       rtol=3e-13, atol=1e-22, max_step=1.)
    assert result.success and len(result.t_events[0]) == 1
    assert min(result.y[0]) > 0
    return result.t[-1]


def bare_excess(s, t, d, delta, coeff):
    """Compute the tiny bare difference by subtracting at 72 digits."""
    with localcontext() as ctx, mp.workdps(85):
        ctx.prec = 72
        three_pi = D(str(3*mp.pi))
        scale = three_pi*coeff/d**2
        gap = three_pi/(s-t)-three_pi/d
        assert gap > 0
        # The bare and effective displacements differ by the log tail.
        tail = (1+(-t).exp()).ln()
        assert abs((d-(s-t))-(delta-tail)) < D("1e-67")
        return gap, gap*t.exp()/t**D('5.5'), scale


def main():
    d, coeff, s0 = reference(95)
    print(f"Predicted limit in inverse coupling units {coeff:.15f}")
    assert isclose(float(coeff), 1/(10*reference_pair(float(d))[0]**2), rel_tol=2e-14)
    print("Direct log model, two Taylor orders and decimal precisions")
    comparisons = []
    for s in [D(25), D(50), s0]:
        first = direct(s, d, 60, 82, D("0.7"))
        second = direct(s, d, 72, 102, D("0.8"))
        t, delta, scaled = second
        assert 0 < delta and abs(first[1]/delta-1) < D('1e-14')
        t_det, check = determinant(float(s), "log", d)
        assert abs(float(t)-t_det) < 1e-9
        assert isclose(float(scaled), check, rel_tol=1e-9)
        print(f"T = {t:13.9f}    d-w = {delta:.12e}    scaled = {scaled:.12f}")
        assert abs(review_equation(float(s))-float(t)) < 1e-9
        if s == s0:
            gap, observed, leading = bare_excess(s, t, d, delta, coeff)
            assert 1.24 < float(observed/leading) < 1.25
            print(f"Bare coupling excess = {gap:.12e}    scaled = {observed:.12f}")
            print(f"Bare coefficient = {leading:.14f}    mass factor = {1/leading.sqrt():.12f}")
        linear, factor = linear_shift(t)
        assert abs(linear/linear_shift(t, 48)[0]-1) < D("1e-22")
        comparisons.append((t, factor/(10*coeff), delta/linear))
    print("Equal log intervals, linear correction and nonlinear/linear ratio")
    print("T             linear/leading       ratio        ratio/(T/10)")
    for t, error, ratio in comparisons:
        print(f"{t:9.4f}       {error:12.9f} {ratio:13.9f}     {10*ratio/t:12.9f}")
    print("Ratio to predicted leading term")
    forward = []
    print("s            step             log         massive")
    for s, limit in [(110, .26), (500, .05), (1300, .02), (6000, .0041)]:
        modes = ('step', 'log', 'massive')
        data = {mode: determinant(s, mode, d) for mode in modes}
        values = [data[mode][1]/float(coeff) for mode in modes]
        assert all(abs(v-1) < limit for v in values)
        print(f"{s:<5}"+"".join(f"{v:15.9f}" for v in values))
        p, q = (input_correction(s, *data[mode], mode) for mode in modes[1:])
        forward.append((s, p, q, p-q))
    print("At fixed s, displacement from the offset law times exp(s)/s**5.5")
    print("s             log          massive        difference")
    for s, p, q, diff in forward:
        assert p > q > 0
        print(f"{s:<6} {p:14.10f} {q:14.10f} {diff:14.10f}")
    p0, q0 = (float(coeff)*exp(float(d)-off) for off in (0., 5/3))
    print(f"limit  {p0:14.10f} {q0:14.10f} {p0-q0:14.10f}")
    assert all(isclose(x, y, rel_tol=.002)
               for x, y in zip(forward[-1][1:], (p0, q0, p0-q0), strict=True))
    print("Numerical checks passed. These comparisons are separate from the Lean proof.")


if __name__ == "__main__":
    main()
