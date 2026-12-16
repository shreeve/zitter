"""Independent numerical checks on the axial mass and spin-width results.

NumPy and SciPy. Use raw matrices, finite differences, quadrature and a
linear program. The last test relaxes the wave equation to two scalar
inequalities, so it cannot certify realization by a Dirac wave.
"""

from math import atan, copysign, cos, exp, hypot, log, log1p, pi, sin, sqrt

import numpy as np
from scipy.integrate import quad, quad_vec
from scipy.optimize import brentq, linprog
from scipy.sparse import diags, eye, hstack, vstack


PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
ALPHA = np.array([-np.kron(PAULI[0], p) for p in PAULI])
BETA = np.kron(PAULI[2], np.eye(2))
H = -np.kron(PAULI[0], np.eye(2))


def channel(m, b, position):
    x, y, z = position
    r = hypot(b, z)
    angle = -atan(z / b) / 2
    u = exp(-(x*x + y*y)/2 - m*r) * np.array([cos(angle), 0, 1j*sin(angle), 0])
    return u, -b*m/r - b/(2*r*r), np.array([-y, x, 0])


def residual(wave, position, m, step):
    """Static Dirac equation at unit coupling and zero frequency."""
    u, v, a = wave(position)
    error = -m * (BETA @ u) - v * u
    for alpha, ai, axis in zip(ALPHA, a, np.eye(3)):
        samples = [wave(position + j * step * axis)[0] for j in (-2, -1, 1, 2)]
        du = np.array([1, -8, 8, -1]) @ samples / (12 * step)
        error += alpha @ (1j * du + ai * u)
    return np.linalg.norm(error) / np.linalg.norm(u)


def check_channel():
    errors = []
    for m in (-0.75, 0.0, 0.5, 1.7):
        for b in (0.1, 0.7, 4.0):
            for point in ([0, 0, 0], [0.7, -0.2, 0.03], [-0.3, 1.2, -1.1]):
                errors.append(residual(lambda x: channel(m, b, x), np.array(point), m, 1e-4))
    print(f"Channel, maximum relative equation residual {max(errors):.3g}")
    assert max(errors) < 1e-9


def check_readings():
    # The transverse Gaussian contributes the same factor pi to each integral.
    for m in (0.5, 1.3):
        k = 0.7
        for b in (0.9, 0.1, 0.01, 0.001):
            def data(z):
                u = channel(m, b, (0, 0, z))[0]
                rho = np.vdot(u, u).real
                spin = np.vdot(u, H @ ALPHA[2] @ u).real
                p = np.vdot(u, H @ BETA @ u).imag
                return np.array([rho, spin, z*p, k*cos(k*z)*spin,
                                 sin(k*z)*p, (2*m*z)**2 * rho])

            values, err = quad_vec(data, 0, np.inf, epsabs=1e-12, epsrel=1e-12)
            assert err < 1e-9
            n, s, dipole, a, p, width = values
            np.testing.assert_allclose([s/n, -s/(2*dipole), -a/(2*p)],
                                       [1, m, m], atol=1e-11, rtol=0)
            for ds in (-0.006, 0.006):
                for dp in (-0.003, 0.003):
                    measured = -(a + ds) / (2 * (p + dp))
                    margin = abs(p + dp) - abs(dp)
                    assert margin > 0
                    bound = (abs(ds) + 2*abs(measured)*abs(dp)) / (2*margin)
                    assert abs(m - measured) <= bound + 1e-12
            assert 2 < width/n < 2*exp(2*m*b)
            print(f"m={m}, b={b}, Fourier reading {-a/(2*p):.9f}, X={width/n:.9f}")


def check_side():
    def side(b, position):
        x, y, z = position
        r = hypot(1, x)
        t = -atan(x)/2
        u = exp(-b*(y*y+z*z)/2 - r/2) * np.kron([cos(t), 1j*sin(t)], [1, 1])
        return u, -1/(2*r) - 1/(2*r*r), np.array([0, -b*z, b*y])

    for b in (0.1, 1.0, 25.0):
        for point in (np.zeros(3), np.array([0.3, 0.2, -0.1])):
            assert residual(lambda p: side(b, p), point, 0.5, 1e-5) < 1e-8

        def data(z):
            u = side(b, (0, 0, z))[0]
            rho = np.vdot(u, u).real
            spin = np.vdot(u, H @ ALPHA[2] @ u).real
            return np.array([rho, spin, z*z*rho])

        (n, s, w), _ = quad_vec(data, 0, np.inf, epsrel=1e-12)
        assert abs(s/n) < 1e-12 and abs(w/n - 1/(2*b)) < 1e-12
    print("Perpendicular channel, zero axial spin and X = 1/(2b) at three strengths")


def lower(s):
    return 2 * (s + (1-s)*log1p(-s))


def half_angle(t):
    a, b = max(1 + t, 0)**4, max(1 - t, 0)**4
    return -pi/4 * (a-b)/(a+b)


def rounded_abs(e, z):
    v = min(abs(z)/e, 1)
    return e*quad(lambda t: -sin(2*half_angle(t)), 0, v, epsabs=3e-14,
                  epsrel=3e-14)[0] + max(abs(z) - e, 0)


def bend(e, length, position):
    """Set 2m = q = 1. The centroid shifts along x."""
    x, y, z = position
    dz = max(abs(z) - length, 0)

    def tilt(v):
        b = v*v / e**3
        return b * sqrt(2 + b*b)

    shift = copysign(quad(tilt, 0, dz, epsabs=1e-13, epsrel=1e-13)[0], z)
    b = dz*dz/e**3
    c = 1 + b*b
    slope = tilt(dz)
    h = atan(slope)/2
    nx, nz = sin(2*h), cos(2*h)
    hp = copysign(2*dz/e**3/(c * sqrt(2 + b*b)), z)
    theta = half_angle(z/e)
    r = (x-shift)**2 + y*y + rounded_abs(e, z) + dz**5 / (5*e**6)
    chi = np.array([cos(h), sin(h)])
    spinor = sqrt(c)*exp(-r/2)*np.kron([cos(theta), 1j*sin(theta)], chi)
    lx, ly = shift - x, -y
    lz = -slope * lx + slope * hp + c * sin(2*theta)/2
    a = np.array([nz*ly, -nz*lx + nx*lz + nz*hp, -nx*ly])
    u, v = max(1+z/e, 0), max(1-z/e, 0)
    thp = -2*pi * u**3 * v**3 * (u + v) / (e*(u**4 + v**4)**2)
    return spinor, thp - cos(2*theta)/2, a


def bend_moments(e, s):
    # Position the start of the bend so the polarization equals s.
    d = e**1.2
    # In y=(z-L)/d the extra exponent is y**5/5. At y=5 it is
    # 625, so direct tail integration through 5 resolves the layer.
    j = d*quad(lambda u: exp(-d*u-u**5/5), 0, 5, epsabs=1e-13)[0]
    def f(z):
        return exp(-rounded_abs(e, z))

    n = quad(f, 0, e)[0] + f(e)
    length = log((1-j) * f(e) * exp(e) / (n*(1-s)))
    assert length > e

    def measure(z):
        dz = max(z - length, 0)
        c = 1 + dz**4/e**6
        w = f(z) * exp(-dz**5/(5*e**6))
        return w * np.array([c, 1, c*z*z])

    head = quad_vec(measure, 0, length, points=[e], epsrel=1e-12)[0]
    tail = quad_vec(lambda u: d*measure(length+d*u), 0, 5, epsrel=1e-12)[0]
    total, spin, width = head + tail
    assert abs(total/n - 1) < 1e-9 and abs(spin/n - s) < 1e-9
    return length, width/total


def check_bends():
    errors = []
    for e, length in [(0.3, 1.2), (0.1, 0.5)]:
        for z in (0.0, 0.3*e, -0.7*e, 0.9*e, -1.2*e, length - 0.3*e,
                  length + 0.1*e, -length - 0.4*e, length + 1.3*e**1.2):
            for x, y in ((0.0, 0.0), (-0.3, 0.7)):
                point = np.array([x, y, z])
                def wave(p):
                    return bend(e, length, p)

                u = wave(point)[0]
                assert np.linalg.norm((ALPHA @ u) @ np.conjugate(u)) < 1e-13 * np.vdot(u, u).real
                errors.append(residual(wave, point, 0.5, 3e-5 * e**1.2))
    print(f"Bent channel, maximum relative equation residual {max(errors):.3g}")
    assert max(errors) < 1e-7
    for s in (0.2, 0.5, 0.81331, 0.985):
        widths = [bend_moments(e, s)[1] for e in (0.10, 0.01, 0.001, 0.0001)]
        print(f"s={s:.5f}, target {lower(s):.10f}, X", np.round(widths, 10))
        assert min(widths) >= lower(s) - 1e-10
        assert np.all(np.diff(widths) < 0)
        assert widths[-1] < lower(s) + 1e-6


def check_relaxation():
    """Even profiles on the line. Scale to unit number on the positive half.

    F is linear on each cell, with last endpoint zero, and rho is constant.
    Bound both endpoint values of |F| as well as |F'| by rho on each cell.
    Variables are nodal F and cell rho, both multiplied by the mesh size.
    The equality rows and second moment use exact polynomial integrals.
    """
    cap = brentq(lambda s: lower(s) - 1, 0, 0.9999)
    print(f"X=1, polarization limit {cap:.12f}")
    assert 0.81331 < cap < 0.81332
    targets = (0.4, 0.65, cap, 0.91, 0.985)
    previous = np.full(len(targets), np.inf)
    for n in (125, 250, 500, 1000):
        dx = 7/n
        mid = (np.arange(n) + 0.5)*dx
        left, right = eye(n), diags([1.0], [1], shape=(n, n))
        slope = (right - left)/dx
        tests = (left, -left, right, -right, slope, -slope)
        inequality = vstack([hstack([a, -left]) for a in tests])
        equality = np.kron(np.eye(2), np.ones([1, n]))
        equality[0, 0] = 0.5
        errors = []
        for s in targets:
            result = linprog(np.r_[np.zeros(n), mid**2 + dx**2/12],
                             A_ub=inequality, b_ub=np.zeros(6*n),
                             A_eq=equality, b_eq=[s, 1],
                             bounds=[(None, None)]*n + [(0, None)]*n,
                             method="highs")
            assert result.success, result.message
            errors.append(result.fun - lower(s))
        print(f"{n:4d} cells, excess over bound", np.round(errors, 7))
        assert min(errors) > -1e-8 and np.all(errors < previous)
        previous = np.asarray(errors)
    assert max(previous) < 0.03


if __name__ == "__main__":
    check_channel()
    check_readings()
    check_side()
    check_bends()
    check_relaxation()
