"""Independent spatial tests for the stationary inverse theorem.

Run with NumPy. These vector fields test the signed Maxwell pairing.
They are not self-consistent spinors. Use direct six-dimensional Gaussian
quadrature in the original two-point integral, including a gradient that
changes the vector field but leaves the Maxwell operator unchanged.
"""

from math import pi, sqrt

import numpy as np
from numpy.polynomial.hermite import hermgauss


def nodes():
    """Tensor rule for the probability weight exp(-|x|^2)/pi^3 on R^6."""
    grid, weights = hermgauss(5)
    index = np.indices((len(grid),) * 6).reshape(6, -1).T
    return grid[index[:, :3]], grid[index[:, 3:]], weights[index].prod(axis=1) / pi**3


def dot(x, y):
    return np.einsum("ij,ij->i", x, y)


def swirl(x):
    """The polynomial part of (-y,x,0) exp(-r^2)."""
    return np.column_stack((-x[:, 1], x[:, 0], np.zeros(len(x))))


def shear(x):
    """The polynomial part of the gradient of xy exp(-r^2)."""
    return np.column_stack((x[:, 1], x[:, 0], np.zeros(len(x)))) - (
        2 * x[:, 0] * x[:, 1]
    )[:, None] * x


def source(x, c):
    """The divergence-free source (Delta V - grad div V)/c."""
    return ((4 * dot(x, x) - 10) / c)[:, None] * swirl(x)


def check_pairing():
    t, w, weights = nodes()
    errors = []
    count = 0
    for c in (-2.0, 1.0, 3.0):
        for shift in (-7.0, 0.0, 11.0):
            last = 0.0
            for a in (0.125, 0.25, 0.5, 1, 2, 4, 8, 32):
                # |x|^2+|y|^2+a^2|y-x|^2 = |t|^2+|w|^2.
                b = a * a + 0.5
                x = t / sqrt(2) - w / (2 * sqrt(b))
                y = t / sqrt(2) + w / (2 * sqrt(b))
                jacobian = pi**1.5 / (2 * b) ** 1.5
                current = source(x, c)
                field = swirl(y) + shift * shear(y)
                pair = dot(current, field)
                # Divide all three integrals by pi^(3/2).
                average = jacobian * a**3 * (weights @ pair)
                derivative = jacobian * (weights @ (
                    (3 * a**2 - 2 * a**4 * dot(y - x, y - x)) * pair
                ))
                signed_square = -0.5 * c * jacobian * (
                    weights @ dot(current, source(y, c))
                )

                # The curl part has two linear Fourier factors. Together
                # with the Laplacian this gives a fourth Gaussian moment.
                central = -2.5 * (pi / 2) ** 1.5 / c
                expected = central * (a * a / b) ** 3.5
                slope = expected * 3.5 / (a * b)
                errors.extend((abs(average - expected), abs(derivative - slope),
                               abs(derivative - signed_square)))
                assert c * average < c * last
                assert c * derivative < 0
                last = average
                count += 1
    assert max(errors) < 1e-10
    print(f"Gaussian flow: {count} signed comparisons, max error {max(errors):.3g}")


if __name__ == "__main__":
    check_pairing()
