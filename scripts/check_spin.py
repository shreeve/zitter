"""Independent numerical checks on the axial mass and spin-width results.

NumPy and SciPy. Use raw matrices, finite differences, quadrature and a
linear program. The last test relaxes the wave equation to two scalar
inequalities, so it cannot certify realization by a Dirac wave.
"""

from math import atan, cos, exp, hypot, log1p, sin

import numpy as np
from scipy.integrate import quad_vec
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


def lower(s):
    return 2 * (s + (1-s)*log1p(-s))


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
    check_relaxation()
