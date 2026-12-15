"""Direct Dirac-current checks for the prescribed rotating null pattern.

Run with NumPy. Use the four components and the current matrices, without
the reduced velocity or null-condition formulas. The field length, c and
hbar are one. No experimental constants are used.
"""

import numpy as np

PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
ALPHA = np.array([-np.kron(PAULI[0], sigma) for sigma in PAULI])


def column(m, time, position, degree=1, winding=1, factor=1):
    """Polynomial pair xi^k and factor * xi^(k-n) eta^n, with the common seed."""
    x, y, z = position
    den = 1 + np.dot(position, position)
    xi, eta = 2*(x+1j*y)/den, (2-den+2j*z)/den
    seed = np.array([1+1j*z, 1j*x-y]) / den**1.5
    phase = np.exp(1j*m*time)
    return np.kron([xi**degree/phase, factor*xi**(degree-winding)*eta**winding*phase],
                   seed) / np.pi


def velocity(psi):
    density = np.vdot(psi, psi).real
    if density <= 0:
        raise ValueError("No velocity at a node")
    return (psi.conj() @ (ALPHA @ psi).T).real / density


def speed_deficit_root(psi):
    """Evaluate sqrt(1 - |v|^2) without subtracting almost equal numbers.

    The Clifford relations give (v . alpha)^2 = |v|^2 I. Therefore the
    squared residual of (I - v . alpha) psi divided by density is 1 - |v|^2.
    """
    v = velocity(psi)
    root = np.linalg.norm(psi - v @ (ALPHA @ psi)) / np.linalg.norm(psi)
    if abs(root**2 - (1 - v @ v)) > 1e-13:
        raise ArithmeticError("Current and residual disagree")
    return root


def circle(radius, height, angle):
    return np.array([radius*np.cos(angle), radius*np.sin(angle), height])


def check_torus():
    # A common wave at each m. Opposite azimuths give opposite signs of the overlap.
    errors = []
    for m in (0.13, 0.5, 1.37):
        for a in np.linspace(0, 2*np.pi, 48, endpoint=False):
            r, h = np.sqrt(2)+np.cos(a), np.sin(a)
            start = np.angle(1-r*r-h*h+2j*h)
            for sign in (1, -1):
                for t in (-0.8, 0., 0.6, 1.5):
                    theta = start + 2*m*t + (np.pi if sign < 0 else 0)
                    tangent = np.array([-np.sin(theta), np.cos(theta), 0])
                    psi = column(m, t, circle(r, h, theta))
                    v = velocity(psi)
                    flipped = psi[::-1].conj() * [1, -1, 1, -1]
                    errors.extend([abs(v @ v - 1), abs(v @ tangent + sign/np.sqrt(2)),
                                   np.linalg.norm(velocity(flipped)+v)])
    print(f"Round pattern, largest current or angle error {max(errors):.2e}")
    if max(errors) > 2e-13:
        raise ArithmeticError("Torus, inclination or field reversal failed")


def check_windings():
    errors, controls = [], []
    for n in range(1, 7):
        radius, height, phase = 1.35, -0.45, 0.74
        omega = 1 / radius
        m = n*omega/2
        kappa = (1-radius**2-height**2+2j*height)/(2*radius*np.exp(1j*phase))
        for fraction in np.linspace(0, 1, 61):
            t = 2*np.pi*fraction / omega
            p = circle(radius, height, omega*t+phase)
            for factor in (1., 1.1):
                v = velocity(column(m, t, p, n+2, n, factor/kappa**n))
                (errors if factor == 1 else controls).append(abs(1-v@v))
    print(f"Windings 1 through 6, largest deficit {max(errors):.2e}, "
          f"smallest perturbed deficit {min(controls):.2e}")
    if max(errors) > 2e-13 or min(controls) < 1e-3:
        raise ArithmeticError("Winding or perturbation test failed")


def check_mass():
    # At either equatorial endpoint the label travels at unit speed. A fixed
    # probe and a probe comoving only at t=0 both recover the same mass.
    for radius in (np.sqrt(2)-1, 1., np.sqrt(2), np.sqrt(2)+1):
        height = np.sqrt(max(0., 1-(radius-np.sqrt(2))**2))
        start = np.angle(1-radius**2-height**2+2j*height)
        m = 1 / (2*radius)
        x = circle(radius, height, start)
        v = velocity(column(m, 0, x))
        estimates = []
        for step in (1e-2, 1e-4, 1e-6):
            row = []
            for y in (x, x + step*v + step**2*np.array([0., 0., 1.]),
                      circle(radius, height, start+2*m*step)):
                row.append(speed_deficit_root(column(m, step, y))/(2*step))
            estimates.append(row)
        fixed, moving, tracking = estimates[-1]
        print(f"m = {m:.7f}, fixed {fixed:.7f}, tangent {moving:.7f}, "
              f"following the spot {tracking:.2e}")
        if (abs(fixed-m) > 1e-8 or abs(moving-m) > 5e-6 or tracking > 1e-8
                or abs(estimates[0][1]-m) < abs(moving-m)):
            raise ArithmeticError("Local speed limit or negative control failed")


if __name__ == "__main__":
    check_torus()
    check_windings()
    check_mass()
