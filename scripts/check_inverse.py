"""Check the local inverse Dirac calculation without external data.

Use the project's sign convention for alpha and contravariant qA. Compare
the analytic minimum to a real least-squares fit in eight dimensions. Test
the static example directly by spatial differentiation and the magnetic
field by a numerical curl. Run from the repository root with NumPy.
"""

import numpy as np

from check_spots import ALPHA

IDENTITY = np.eye(4, dtype=complex)
BETA = np.diag([1, 1, -1, -1])
CURRENT = np.array([IDENTITY, *ALPHA])
FRAME = np.array([BETA, *ALPHA])
SOURCE = np.array([IDENTITY, *(-ALPHA)])


def apply(coeffs, matrices):
    return np.einsum("i,ijk->jk", coeffs, matrices)


def real_columns(vectors):
    return np.hstack((vectors.real, vectors.imag)).T


def readout(density, slopes):
    """Only density data enter. Tolerance is for exact test fixtures."""
    rho = density.trace().real
    if abs(rho) < 1e-13:
        return None
    moments = np.trace(FRAME @ density, axis1=-2, axis2=-1).real
    centered = [z - z.trace()*IDENTITY/2 for z in slopes]
    signal = 1j * (CURRENT @ centered).sum(axis=0) @ density
    readings = np.trace(FRAME @ signal, axis1=-2, axis2=-1).real
    scalar = moments[0]
    if abs(scalar) < 1e-13*rho:
        return readings[0]/rho**2
    gap = rho**2 - moments @ moments
    if abs(gap) < 1e-13*rho**2:
        return None
    shift = (rho*signal.trace().real - moments @ readings)/gap
    return (readings[0] - scalar*shift)/rho**2


def jet(u, derivatives):
    density = np.outer(u, u.conj())
    right = derivatives[:, :, None] * u.conj()
    return density, right + right.conj().transpose(0, 2, 1)


def local_checks():
    rng = np.random.default_rng(37193)

    def random_column():
        return rng.normal(size=4) + 1j*rng.normal(size=4)

    # Include null, timelike scalar-zero, regular, blind and nodal columns.
    cases = [
        ([1, 0, 1, 0], True), ([1, 0, 0, 1], True),
        ([1, 0, 1j, 0], True), ([1, 0, 2j, 0], True),
        ([1, 0, 0, 0], False), ([3, 0, 1, 0], False),
        ([0, 0, 0, 0], False),
    ]
    cases += [(random_column(), True) for _ in range(250)]
    errors, distances, gauge = [], [], []
    for values, visible in cases:
        u = np.array(values, dtype=complex)
        mass, shift = rng.uniform(-4, 4, size=2)
        # Solve the Hamiltonian equation for the time derivative.
        space = np.array([random_column() for _ in range(3)])
        potential = apply(rng.normal(size=4), SOURCE)
        time = -1j*(mass*BETA + potential) @ u - np.einsum("ijk,ik->j", ALPHA, space)
        derivatives = np.array([time, *space])
        f, z = jet(u, derivatives)
        phase = np.exp(1j*rng.normal())
        changed = derivatives + 1j*rng.normal(size=(4, 1))*u
        f2, z2 = jet(phase*u, phase*changed)
        gauge.append(max(abs(f-f2).max(), abs(z-z2).max()))
        for reading in (readout(f, z), readout(f2, z2)):
            assert (reading is not None) == visible
            if visible:
                errors.append(abs(reading-mass))

        # Direct minimization over four real potential coefficients.
        mat = real_columns(SOURCE @ u)
        target = real_columns(np.array([shift*BETA @ u]))[:, 0]
        fit = np.linalg.lstsq(mat, target, rcond=None)[0]
        distance = np.linalg.norm(mat @ fit - target)**2
        rho = np.vdot(u, u).real
        scalar = np.vdot(u, BETA @ u).real
        pseudo = 2*np.vdot(u[:2], u[2:]).imag
        fraction = 1 if not scalar else pseudo**2/(scalar**2+pseudo**2)
        expected = shift**2 * rho * fraction
        distances.append(abs(expected-distance)/(1+expected))
        assert (distance > 1e-20) == visible

    print(f"{len(cases)} jets plus local rephasings, worst mass error {max(errors):.3g}")
    print(f"Worst data change {max(gauge):.3g}, scaled least-squares error {max(distances):.3g}")
    assert max(errors) < 1e-7
    assert max(gauge) < 1e-12 and max(distances) < 1e-12


def static_wave(point, r):
    x, y, z = point
    u = np.kron([1, r], [1+1j*z, 1j*x-y])
    return u / (np.pi*np.sqrt(1+r*r)*(1+point @ point)**1.5)


def static_potential(point, r, d):
    x, y, z = point
    den = 1 + point @ point
    axis = np.array([2*x*z-2*y, 2*y*z+2*x, 1-x*x-y*y+z*z])/den
    return np.r_[d*(1+r*r), (3/den - 2*r*d)*axis]


def spatial_derivative(f, x, h=2e-4):
    return np.array([(f(x-2*s)-8*f(x-s)+8*f(x+s)-f(x+2*s))/(12*h) for s in h*np.eye(3)])


def static_checks():
    residuals, energy_errors = [], []
    for r in (0., .25, -.5, .99, 1., 1.01, 2.):
        for d in (-3., 0., 1.25):
            mass = (r*r - 1)*d
            for point in (np.zeros(3), np.array([.7, -1.5, .3]), np.array([-4., 2., 11.])):
                u = static_wave(point, r)
                derivatives = spatial_derivative(lambda x: static_wave(x, r), point)
                lhs = 1j*np.einsum("ijk,ik->j", ALPHA, derivatives)
                rhs = (mass*BETA + apply(static_potential(point, r, d), SOURCE)) @ u
                residuals.append(np.linalg.norm(lhs-rhs)/np.linalg.norm(u))
                da = spatial_derivative(lambda x: static_potential(x, r, d), point)
                assert abs(da[:, 0]).max() < 1e-10
                curl = da[:, 1:] - da[:, 1:].T
                field = curl[[1, 2, 0], [2, 0, 1]]
                if not point.any():
                    assert abs(8*r*mass - (r*r-1)*(12-field[2])) < 1e-9
                den = 1 + point @ point
                expected = (12/den**2-8*r*d/den)**2 + (4*r*d/den)**2*(point[:2] @ point[:2])
                energy_errors.append(abs(field @ field-expected)/(1+expected))
    print(f"{len(residuals)} static tests, relative Dirac residual {max(residuals):.3g}, "
          f"scaled magnetic energy error {max(energy_errors):.3g}")
    assert max(residuals) < 1e-9 and max(energy_errors) < 1e-9


if __name__ == "__main__":
    local_checks()
    static_checks()
