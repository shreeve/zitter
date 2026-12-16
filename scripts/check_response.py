"""Fourth-order coefficient from the radial Maxwell--Dirac response.

Run with python3 -B scripts/check_response.py and NumPy/SciPy. No coupling
or moment is supplied to the linear problem. The last test compares with the
nonlinear solver on two small profiles. All reported values are numerical.
"""

from dataclasses import dataclass

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import simpson, solve_bvp

from check_self_field import Axis, radial_seed


@dataclass
class Coefficients:
    norm: float
    norm_rate: float
    magnetic_rate: float
    mixing: float
    raw: float
    reduced: float


def response(r, seed, tol):
    """Solve for F,P,L,D,h,A₁ in the notation of the paper, with B = r A₁."""
    ell = np.array([0, 0, 2, 2, 2, 1])

    def sources(x, y):
        f, p, df, dp = seed.sol(x)
        F, P, L, D, h, _ = y[:6]
        dF, _, dL, _, dh, _ = y[6:]
        gap = 1-2*p
        tide = -f*f-3*dp/x
        # V/r and J/r use the dipole-weighted mean cos² θ = 1/5.
        v = dF-(dL+3*L/x+dh+3*h/x)/5 + dp*f/2 + gap*df/4
        j = df*(F-(L+h)/5) + f*v
        return np.vstack([gap*F-2*P*f+(p-p*p)*f+f**3/3+dp*df/2,
                          -2*f*F-df*df/4,
                          gap*L-2*D*f+tide*f/3,
                          -2*f*L,
                          gap*h+tide*f/2,
                          -j])

    def ode(x, y):
        k = ell[:, None]
        return np.vstack([y[6:], sources(x, y)+k*(k+1)*y[:6]/x**2-2*y[6:]/x])

    def boundary(left, right):
        src = sources(r[:1], left[:, None])[:, 0]
        origin = left[6:]-ell*left[:6]/r[0]-r[0]*src/(2*ell+3)
        outer = right[6:]+(ell+1)*right[:6]/r[-1]
        outer[[0, 2, 4]] = right[[0, 2, 4]]
        return np.r_[origin, outer]

    sol = solve_bvp(ode, boundary, r, np.zeros((12, len(r))), tol=tol, max_nodes=16000)
    if not sol.success:
        raise ArithmeticError(sol.message)
    return sol


def coefficients(seed, linear):
    r = np.linspace(linear.x[0], linear.x[-1], 8193)
    f, p, df, dp = seed.sol(r)
    F, P, L, D, h, A, dF, _, dL, _, dh, _ = linear.sol(r)
    z, b, x = r*df, -r*dp, r*r
    # c(r) = integral from 0 to 1 of t² b(rt) dt. At the regular centre
    # b(t) = f(0)² t²/3 + O(t⁴). Avoid evaluating the spline below the mesh.
    t, weights = leggauss(48)
    t = (t+1)/2
    a = t[:, None]*r
    field = -a*seed.sol(np.maximum(a, r[0]))[3]
    field = np.where(a < r[0], f[0]**2*a*a/3, field)
    c = (weights*t*t/2) @ field

    def integrate(y):
        # Every integrand contains the radial volume factor.
        return simpson(y, x=r)+r[0]*y[0]/3

    n = integrate(x*f*f)
    v = r*dF-(r*dL+3*L+r*dh+3*h)/5-b*f/2+(1-2*p)*z/4
    j = z*(F-L/5)+f*v-z*h/5
    dn = integrate(2*x*f*F+z*z/4)
    dx = integrate(2*x/3*((P-D/5)*f*z+p*j+b*f*(F-L/5)-f*f*r*A)+b*z*z/12-z*v/3)
    hh = integrate(2*x*h*h/15)
    raw = (n/8+dn/2+dx-hh)/n
    # This expression uses only the seed and the two spinor quadrupoles.
    reduced = integrate(x*f*f*(b*b/5-b*c/3-1/60-f*f/16)
                        + (x*(1-2*p)*f-3*z)*L/5
                        + 2*x/15*((b/2-2*c)*f*h-h*h))/n
    leading = integrate(2*x*p*f*z/3+x*b*f*f/3-z*z/6)/n
    if (np.max(L) > 1e-8 or np.max(D) > 1e-8 or np.min(L) > -1e-4
            or abs(leading+0.5) > 5e-8 or abs(raw-reduced) > 5e-8
            or not raw <= -1093/189000):
        raise ArithmeticError("Response violates a sign, boundary or projection check")
    return Coefficients(n, dn, dx, hh, raw, reduced)


def check():
    print("outer nodes    norm rate      magnetic rate    mixing        raw C4         reduced C4")
    results = []
    for inner, outer, tol in ((7e-4, 25, 1e-8), (3e-4, 30, 5e-10), (1.5e-4, 36, 3e-11)):
        r = np.linspace(inner, outer, 500)
        seed = radial_seed(r)
        linear = response(r, seed, tol)
        obs = coefficients(seed, linear)
        print(f"{outer:4} {len(linear.x):5}   {obs.norm_rate:+.9f}   {obs.magnetic_rate:+.9f}"
              f"   {obs.mixing:.9f}  {obs.raw:+.10f}  {obs.reduced:+.10f}")
        results.append(obs)
    if max(abs(c.raw-obs.raw) for c in results) > 2e-8:
        raise ArithmeticError("Response changed under mesh refinement")
    print(f"N0 = {obs.norm:.10f}, coefficient in coupling units = {obs.raw/obs.norm**4:+.10f}")

    model = Axis(4)
    errors = []
    for eps in (0.05, 0.025):
        sol = model.solve(r, seed, eps, 3e-10)
        full = model.observables(sol, eps)
        rate = (full.charge_scale-obs.norm)/eps**2
        ratio = full.identity/eps**4
        print(f"eps = {eps:.3f}, nonlinear norm rate = {rate:+.9f}, moment ratio = {ratio:+.9f}")
        errors.append((abs(rate-obs.norm_rate), abs(ratio-obs.raw)))
    if not all(e2 < 0.35*e1 for e1, e2 in zip(*errors)) or max(errors[-1]) > 5e-4:
        raise ArithmeticError("Nonlinear profiles do not approach the computed response")
    print("The sign bound is analytic. The displayed decimal estimates are not certified.")


if __name__ == "__main__":
    check()
