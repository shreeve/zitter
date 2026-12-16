"""Independent numerical checks of the finite-cutoff ladder model.

Use the measured masses only for comparison and inverse fits. Inputs
  https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf
  https://pdg.lbl.gov/2026/listings/rpp2026-list-tau.pdf
Physics conventions and limitations are discussed in paper/gap.tex.
These floating-point experiments complement the exact Lean inequalities.
"""
from math import exp, log, pi, sqrt

PLANCK, PLANCK_ERR = 1.220890e22, 0.000014e22  # MeV, unreduced
INVERSE_ALPHA, ALPHA_ERR = 137.035999177, 0.000000021
ME, ME_ERR = 0.51099895069, 0.00000000016
RATIO, RATIO_ERR = 206.7682827, 0.0000046
TAU, TAU_ERR = 1776.93, 0.09
MASSES = (ME, ME * RATIO, TAU)
A0 = 3 / (4 * pi * INVERSE_ALPHA)


def check_inputs():
    """Check the corners of a conservative box of five quoted errors."""
    for sign in (-5, 5):
        p = PLANCK + sign * PLANCK_ERR
        e = ME - sign * ME_ERR
        mu = e * (RATIO - sign * RATIO_ERR)
        tau = TAU - sign * TAU_ERR
        assert 137.035999 < INVERSE_ALPHA + sign * ALPHA_ERR < 137.03601
        assert 560e42 < (p/e)**2 < 580e42
        assert 92.38 < 2*log(p/mu) < 92.41
        assert 86.73 < 2*log(p/tau) < 86.76


def shoot(a, step, scaled=False):
    """From M(0)=1, find the crossing and the first zero of M+xM'.

    Use t=log x. Integrate either log M and w=-d(log M)/dt, or
    F=exp(t/2) M and V=exp(t/2) (M+xM'). RK4, with a fresh partial
    step in a bracket to locate each of the events.
    """
    assert 0.25 < a < 0.26 and 0 < step <= 0.1
    t = -26.0
    x = exp(t)
    if scaled:
        y, z = sqrt(x)*(1-a*x/2), sqrt(x)*(1-a*x)

        def rhs(t, y, z):
            return z-y/2, z/2-a*y/(1+exp(-2*t)*y*y)

        def events(t, y, z):
            return y-exp(t), z
    else:
        y, z = -a*x/2, a*x/2

        def rhs(t, y, z):
            return -z, z*z-z+a/(1+exp(2*y-t))

        def events(t, y, z):
            return 2*y-t, 1-z

    def rk(t, y, z, dt):
        s = dt/2
        b, c = rhs(t, y, z)
        d, e = rhs(t+s, y+s*b, z+s*c)
        f, g = rhs(t+s, y+s*d, z+s*e)
        j, k = rhs(t+dt, y+dt*f, z+dt*g)
        return y+dt*(b+2*d+2*f+j)/6, z+dt*(c+2*e+2*g+k)/6

    roots = []
    while t < 180:
        ny, nz = rk(t, y, z, step)
        i = len(roots)
        if events(t+step, ny, nz)[i] <= 0:
            assert events(t, y, z)[i] > 0
            lo, hi = 0.0, step
            for _ in range(40):
                mid = (lo+hi)/2
                if events(t+mid, *rk(t, y, z, mid))[i] > 0:
                    lo = mid
                else:
                    hi = mid
            roots.append(t+(lo+hi)/2)
            if len(roots) == 2:
                return roots[1]-roots[0]
        t, y, z = t+step, ny, nz
    raise ArithmeticError("No event within the integration band")


def verified(a):
    estimates = [shoot(a, dt, scaled)
                 for scaled in (False, True) for dt in (0.02, 0.01)]
    assert max(estimates)-min(estimates) < 2e-6, estimates
    T = estimates[-1]
    assert 2.45 < pi/sqrt(a-0.25)-T < 3.75
    return T


def fit(m):
    """Invert the normalized equation, using the mass in this step only."""
    T = 2*log(PLANCK/m)
    lo, hi = [0.25+(pi/(T+d))**2 for d in (3.75, 2.45)]
    assert shoot(lo, 0.04) > T > shoot(hi, 0.04)
    for _ in range(27):
        mid = (lo+hi)/2
        if shoot(mid, 0.04) > T:
            lo = mid
        else:
            hi = mid
    a = (lo+hi)/2
    assert abs(verified(a)-T) < 3e-6
    return a


def fixed_point(n, f):
    """Frozen two-loop fundamental SU(n), f Dirac flavors."""
    den = (13*n*n-3)*f - 34*n**3
    assert den > 0 and 11*n > 2*f
    return 6*(n*n-1)*(11*n-2*f)/(4*den)


def main():
    check_inputs()
    b = (1-sqrt(1-4*A0))/2
    s = (ME/PLANCK)**2
    bare = (1-b)*s**b
    assert 1/600 < b < 1/500 and 1e-45 < s < 2e-45 and bare > 0.83
    print(f"weak coefficient {A0:.12g}, b {b:.12g}, source fraction >= {bare:.8f}")
    print(f"contact critical value {(1-b)**2:.12g}")
    print("inverse fits using the three masses")
    coeffs = []
    for m in MASSES:
        a = fit(m)
        T = 2*log(PLANCK/m)
        coeffs.append(a)
        print(f"{m:17.9f} MeV   T {T:.8f}   excess {4*a-1:.9f}"
              f"   multiplier {a/A0:.7f}   shift {pi/sqrt(a-0.25)-T:.7f}")
    e, mu, tau = coeffs
    assert 144.0001 < e/A0 < 144.014
    assert 0 < tau-mu < mu-e and e*tau < mu**2
    T = verified(144*A0)
    mass = PLANCK*exp(-T/2)
    print(f"integer 144, T {T:.8f}, mass {mass:.8f} MeV, ratio {mass/ME:.8f}")
    assert 0.39045 < mass < 0.39047
    print("after looking at the target, first few SU(N) examples with F = 4N-1")
    for n in (392, 397, 398, 399, 402):
        a = fixed_point(n, 4*n-1)
        assert 0.0034591 < 4*a-1 < 0.0035504
        print(f"N {n}  F {4*n-1}   excess {4*a-1:.10f}"
              f"   mass {PLANCK*exp(-verified(a)/2):.7f} MeV")


if __name__ == "__main__":
    main()
