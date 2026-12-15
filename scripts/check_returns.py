"""Check the first field-line return and its mass ambiguity.

Run with NumPy. Compare the two homogeneous coordinates up to phase,
including on the third axis. All currents use four-component columns.
The angular grid tests sample paths, while the Lean results cover all times.
"""

import numpy as np

from check_spots import circle, column, speed_deficit_root, velocity
from check_tracks import direction, sphere


def separation(left, right):
    """Absolute determinant of two unit pairs. Zero means the same fibre."""
    a, b = sphere(left)
    c, d = sphere(right)
    return abs(a*d-b*c)


def check_circles():
    errors, gaps = [], []
    count = 0
    for scale, period, speed in ((0.45, 4.2, 0.7), (1.0, 2.7, 1.), (2.2, 6., 1.3)):
        omega = 2*np.pi/period
        radius = speed/omega
        ratio = -radius*scale/2 + 1j/(radius*scale)
        for k in range(1, 7):
            for n in range(1, k+1):
                m = n*np.pi/period
                count += 1
                for t in np.linspace(-0.76, 1.24, 25)*period:
                    x = scale*circle(radius, 1/scale, omega*t)
                    psi = scale**1.5 * column(m, t, x, k, n, ratio**(-n))
                    flipped = psi[::-1].conj() * [1, -1, 1, -1]
                    target = direction(x)
                    errors.extend((np.linalg.norm(velocity(psi)+target),
                                   np.linalg.norm(velocity(flipped)-target),
                                   speed_deficit_root(psi)))
                    # A single wave cycle need not return to the fibre.
                    for j in range(1, n+1):
                        y = scale*circle(radius, 1/scale, omega*(t+j*period/n))
                        (errors if j == n else gaps).append(separation(x, y))
    print(f"{count} circle tests, worst error {max(errors):.2e}, "
          f"earliest-cycle controls separated by at least {min(gaps):.3g}")
    if max(errors) > 1e-12 or min(gaps) < 1e-3:
        raise ArithmeticError("Incorrect winding, return or current")


def check_shifted_powers():
    # In the chart z = xi/eta take the pair eta^k, xi^k + c eta^k.
    # Following a continuous root of z^k = exp(-2imt) - c tests different
    # periods at the same degree. At k=1, c=1 the curve crosses the axis.
    m = 0.78
    errors, gaps = [], []
    for k in range(1, 7):
        for c in ((0.6, 1.0, 1.4) if k == 1 else (0.6, 1.4)):
            samples = 128
            t = np.arange(k*samples+1) * np.pi/(m*samples)
            target = np.exp(-2j*m*t)-c
            roots = abs(target)**(1/k)*np.exp(1j*np.unwrap(np.angle(target))/k)
            eta = 1/np.sqrt(1+abs(roots)**2)
            xi = roots*eta
            xyz = np.array([xi.real, xi.imag, eta.imag])/(1+eta)
            if c == 1.0 and np.linalg.norm(xyz[:, 0]) != 0:
                raise ArithmeticError("Missed the axial crossing")
            first = k if c < 1 else 1
            for j in range(1, k+1):
                d = separation(xyz[:, 0], xyz[:, j*samples])
                (errors if j % first == 0 else gaps).append(d)
            for time, x in zip(t, xyz.T):
                a, b = sphere(x)
                phase = np.exp(1j*m*time)
                seed = column(m, time, x, 0, 0)[:2]*phase
                psi = np.kron([b**k/phase, (a**k+c*b**k)*phase], seed)
                errors.append(speed_deficit_root(psi))
    print(f"Shifted powers and axis, worst error {max(errors):.2e}, "
          f"distinct fibres separated by at least {min(gaps):.3g}")
    if max(errors) > 1e-12 or min(gaps) < 1e-3:
        raise ArithmeticError("Incorrect period for a shifted power")


if __name__ == "__main__":
    check_circles()
    check_shifted_powers()
