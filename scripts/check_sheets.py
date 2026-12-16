"""Independent checks of the density-only Maxwell--Dirac calculation.

Run with NumPy and SciPy. The exact part works in the original spinor
slots and potentials, expanding ordinary Taylor coefficients as rational
numbers. It uses neither the light-cone variables nor the six derivative
identities being tested. The numerical part uses sampled density matrices.
"""

from fractions import Fraction as F
from math import factorial, isqrt

import numpy as np
from scipy.integrate import solve_ivp

from check_inverse import BETA, CURRENT, FRAME, IDENTITY, SOURCE, apply, jet

SIGN = np.array([1, -1, -1, -1])


def series(m, q, r, electric, magnetic, slope=0, order=6):
    """At zero, psi=(r,0,0,0), qA=(electric,0,magnetic,0), (qA^2)'=slope."""
    m, q = F(m), F(q)
    f, g, b, h, p, l = [[F(x)] for x in [r, 0, electric, magnetic, 0, slope]]

    def product(x, y, n):
        return sum(x[i]*y[n-i] for i in range(n+1))

    # f and i*g occupy slots 0 and 3. The scalar and spatial potential
    # components are b=q A^0 and h=q A^2.
    for n in range(order):
        f.append((m*g[n] - product(b, g, n) - product(h, f, n))/(n+1))
        g.append((m*f[n] + product(b, f, n) + product(h, g, n))/(n+1))
        b.append(p[n]/(n+1))
        h.append(l[n]/(n+1))
        p.append(-q*q*(product(f, f, n) + product(g, g, n))/(n+1))
        l.append(2*q*q*product(f, g, n)/(n+1))

    density = [(product(f, f, i) + product(g, g, i))*factorial(i)
               for i in range(order+1)]
    return density, f, g


def exact_root(x):
    assert x >= 0
    y = F(isqrt(x.numerator), isqrt(x.denominator))
    assert y*y == x
    return y


def recover(n):
    """Raw density derivatives only. Intended for exact model data."""
    if n[0] <= 0:
        return None
    y = [x/n[0] for x in n]
    d = y[1]
    if not d and y[2]:
        return None
    b = y[3]/d if d else F(0)
    w = 2*y[2] - d*d - b
    r4 = y[4] - b*y[2]
    if not w:
        p = -r4/4
        strength = exact_root((y[6] - b*y[4] + 60*d*d*p)/4)
        return p/strength, strength/n[0]
    mass = abs(d*d - y[2])/(2*exact_root(w))
    p = (2*r4 - (y[5] - b*y[3])/d)/12
    return mass, p/(mass*n[0])


def exact_checks():
    a = series(1, 2, 1, -1, -F(1, 2))[0]
    b = series(4, 1, 1, -4, -F(1, 2))[0]
    assert a[:6] == b[:6] == [1, 1, 1, 1, -15, -79]
    assert a[6] == -191 and b[6] == -251
    assert recover(a) == (1, 4) and recover(b) == (4, 1)
    print("Matching derivatives 0..5:", [int(x) for x in a[:6]])
    print("Sixth derivatives for (m,q)=(1,2) and (4,1):", int(a[6]), int(b[6]))

    count = 0
    for m in [F(1, 3), F(1), F(4)]:
        for q in [-F(2), F(1, 7), F(3, 2)]:
            for r in [F(1, 5), -F(2)]:
                for electric in [-m, -2*m, -F(5, 4), -4*m/5]:
                    for magnetic in [F(0), m/3, -m/4]:
                        n = series(m, q, r, electric, magnetic)[0]
                        if not magnetic and electric != -m:
                            assert recover(n) is None
                        else:
                            assert recover(n) == (m, q*q)
                        count += 1
    print("Exact scalar cases including singular branches:", count)

    # w=m-1 gives common columns through order two, including phases.
    _, f, g = series(1, 1, 1, -F(3, 2), F(1, 2))
    for w in [F(0), F(1, 8192), F(1, 100000)]:
        for q in [-2, 1, F(3, 2)]:
            _, u, v = series(1+w, q, 1, -F(3, 2)-w, F(1, 2), -w)
            assert u[:3] == f[:3] and v[:3] == g[:3]


def chart(density, slopes, k):
    """Construct the potential and the mass direction without wave or field."""
    rho = density.trace().real
    scalar = (BETA @ density).trace().real
    current = np.trace(CURRENT @ density, axis1=-2, axis2=-1).real
    centered = [z - z.trace()*IDENTITY/2 for z in slopes]
    signal = 1j * (CURRENT @ centered).sum(axis=0) @ density
    moments = np.trace(FRAME @ signal, axis1=-2, axis2=-1).real
    projected = (moments[0]/scalar*current - np.r_[0, moments[1:]])/rho**2
    phase = SIGN*(slopes @ density)[:, k, k].imag/(rho*density[k, k].real)
    return projected + phase, current/scalar


def chart_checks():
    rng = np.random.default_rng(37218)
    errors = []
    for _ in range(250):
        u = rng.normal(size=4) + 1j*rng.normal(size=4)
        spatial = rng.normal(size=(3, 4)) + 1j*rng.normal(size=(3, 4))
        mass = rng.uniform(-3, 3)
        potential = rng.normal(size=4)
        time = -1j*(mass*BETA + apply(potential, SOURCE)) @ u
        time -= np.einsum("ijk,ik->j", CURRENT[1:], spatial)
        derivatives = np.array([time, *spatial])
        density, slopes = jet(u, derivatives)
        for k in range(4):
            data, direction = chart(density, slopes, k)
            expected = potential + mass*direction + SIGN*(derivatives[:, k]/u[k]).imag
            errors.append(abs(data-expected).max())
    print(f"{len(errors)} local phase charts, maximum error {max(errors):.3g}")
    assert max(errors) < 2e-9


def sampled_sheet(m, q, w, step):
    """Integrate the original spinor and potential components in both directions."""
    def rhs(_, state):
        f, g, b, h, p, l = state
        return [(m-b)*g-h*f, (m+b)*f+h*g, p, l,
                -q*q*(f*f+g*g), 2*q*q*f*g]

    def side(sign):
        grid = sign*step*np.arange(7)
        sol = solve_ivp(rhs, (0, grid[-1]), [1, 0, -m-.5, .5, 0, -w],
                        t_eval=grid, method="DOP853", rtol=1e-13, atol=1e-14,
                        max_step=step)
        assert sol.success
        return sol.y.T

    states = np.vstack([side(-1)[:0:-1], side(1)])
    densities = []
    for f, g, *_ in states:
        u = np.array([f, 0, 0, 1j*g])
        densities.append(np.outer(u, u.conj()))
    return np.array(densities)


def infer_from_samples(ds, step):
    # Seven-point differences of the supplied matrix samples only.
    first = np.array([-1, 9, -45, 0, 45, -9, 1])/(60*step)
    second = np.array([2, -27, 270, -490, 270, -27, 2])/(180*step**2)
    data, directions = [], []
    for i in range(3, 10):
        slopes = np.zeros((4, 4, 4), complex)
        slopes[1] = np.einsum("i,ijk->jk", first, ds[i-3:i+4])
        a, u = chart(ds[i], slopes, 0)
        data.append(a)
        directions.append(u)
    # In this geometry the Maxwell operator is minus the second derivative
    # for the two transverse components, including the scalar one.
    j = np.trace(CURRENT @ ds[6], axis1=-2, axis2=-1).real
    c, k = -second @ directions, -second @ data
    values = np.linalg.solve(np.stack((c, j), axis=1)[[0, 2]], k[[0, 2]])
    return values, c[[0, 2]], k[[0, 2]]


def sampled_checks():
    errors = []
    for mass in [.25, 1, 1 + 1/8192, 2, 4]:
        for charge in [-2, .5, 1, 1.5]:
            for slope in [0, 1/8192, -1/8192]:
                step = .004
                densities = sampled_sheet(mass, charge, slope, step)
                result, c, k = infer_from_samples(densities, step)
                errors.append(max(abs(result-[mass, charge**2]).max(), abs(c+1).max(),
                                  abs(k-[charge**2-mass, -mass]).max()))
    print(f"{len(errors)} sampled sheets, maximum reconstruction error {max(errors):.3g}")
    assert max(errors) < 3e-6


def axial_profile(mass, charge, phase, voltage, field, steps):
    """Integrate the full four-component equation in the z direction.

    The electric variables are A^0 and its derivative. No density
    derivative, crossing condition or spin reduction enters the solver.
    """
    def rhs(_, state):
        psi, v, w = state[:4], state[4], state[5]
        current = np.vdot(psi, psi).real
        dpsi = -1j * CURRENT[3] @ (mass * BETA @ psi + charge * v * psi)
        return np.r_[dpsi, w, -charge * current]

    initial = np.array([np.cos(phase), 0, 1j * np.sin(phase), 0, voltage, field])
    z = np.linspace(-3, 3, 2 * steps + 1)
    sides = []
    for sign in [-1, 1]:
        grid = sign * z[steps:]
        sol = solve_ivp(rhs, (0, grid[-1]), initial, t_eval=grid, method="DOP853",
                        rtol=2e-12, atol=2e-14)
        assert sol.success
        sides.append(sol.y)
    states = np.column_stack((sides[0][:, :0:-1], sides[1]))
    psi = states[:4]
    assert abs(psi[[1, 3]]).max() < 1e-12
    spatial = np.einsum("ij,aik,kj->aj", psi.conj(), CURRENT[1:], psi)
    assert abs(spatial).max() < 1e-11
    return z, np.sum(abs(psi)**2, axis=0)


def axial_length(z, density):
    """Inverse of the largest interior log slope in sampled data."""
    slope = np.diff(np.log(density)) / np.diff(z)
    return 1 / abs(slope).max()


def axial_checks():
    """No charge, potential, mass or brightness input to axial_length."""
    for mass, charge, phase, voltage, field in [
        (.5, 1., 0., 0., 0.), (.5, -.7, .27, 1.1, -.2),
        (1., .5, -.38, .3, .3), (.25, -1.1, 1.1, -.5, .1)
    ]:
        z, rho = axial_profile(mass, charge, phase, voltage, field, 4096)
        estimates = [axial_length(z[::k], rho[::k]) for k in (128, 16, 1)]
        errors = np.abs(np.array(estimates) * (2 * mass) - 1)
        print(f"Axial sheet m={mass:g}, q={charge:g}, relative errors", errors)
        assert min(estimates) * 2 * mass >= 1 - 1e-9
        assert errors[-1] < 1e-5
        assert np.isclose(axial_length(2.7 * z, 1e4 * rho), 2.7 * estimates[-1],
                          rtol=2e-10, atol=0)


if __name__ == "__main__":
    exact_checks()
    chart_checks()
    sampled_checks()
    axial_checks()
