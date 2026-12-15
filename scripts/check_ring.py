"""Independent 3D quadrature for the positive-energy packet, in hbar = c = 1 units.

Requires NumPy. Integrate the original four columns over polar cosine, azimuth,
and energy. No angular reduction or analytic time transform in the quadrature.
The common normalization of the packet is omitted on both sides.
"""
import numpy as np
from numpy.polynomial.legendre import leggauss


def packet(m, radius, phi, t, perturb=0.0):
    cutoff = np.hypot(m, 2 / radius)
    # Surface measure dOmega/(4 pi), polar axis z (normal to the ring).
    nz, w = leggauss(48)
    az = 2 * np.pi * np.arange(96) / 96
    transverse = np.sqrt(1 - nz[:, None] ** 2) * np.exp(1j * az)
    radial = (transverse * np.exp(-1j * phi)).real
    # Composite Gauss-Legendre integration of the energy excess u on [0, 48].
    v, dv = leggauss(16)
    result = np.zeros((2, 4), dtype=complex)
    for start in range(0, 48, 2):
        u = start + 1 + v
        energy = cutoff + u
        p = np.sqrt(energy**2 - m**2)
        s, L = radius * p, radius * (energy + m)
        f = np.sin(s) / s
        g = (np.sin(s) - s * np.cos(s)) / s**3
        det = f**2 - 3*f*g + s**2*g**2
        a = (f + (L-3)*g) / det
        b = (s**2*g - L*f) / det
        angular = a[:, None] + (1 + perturb)*b[:, None]*nz**2
        waves = np.exp(1j*s[:, None, None]*radial)
        waves *= (angular*w/2)[:, :, None] / len(az)
        upper = waves.sum(axis=(1, 2))
        lower_z = (waves*nz[None, :, None]).sum(axis=(1, 2))
        lower_xy = (waves*transverse).sum(axis=(1, 2))
        q = -p/(energy+m)
        columns = np.stack((upper, 0*upper, q*lower_z, q*lower_xy), axis=1)
        h = dv*u*np.exp(-u - 1j*energy*t)
        # i times the partial time derivative contributes energy per mode.
        result += np.stack((h, energy*h)) @ columns
    return result


def check():
    print("m      R       t      phi      relative wave error    relative energy error")
    for m, r, t, phi in [(1, .5, 0, 0), (1, .5, 1, 2), (1, .5, np.pi, 2*np.pi),
                         (2, .8, -2, .7), (.5, 1, 2.5, -1.2)]:
        psi, energy_psi = packet(m, r, phi, t)
        cutoff = np.hypot(m, 2/r)
        envelope = np.exp(-1j*cutoff*t) / (1 + 1j*t)**2
        exact = envelope * np.array([1, 0, 0, -1j*np.exp(1j*phi)])
        wave_err = np.linalg.norm(psi - exact) / np.linalg.norm(exact)
        energy_err = np.linalg.norm(energy_psi - (cutoff + 2/(1+1j*t))*exact)
        energy_err /= np.linalg.norm(energy_psi)
        print(f"{m:<6} {r:<7} {t:<6.3f} {phi:<8.3f} {wave_err:<22.3g} {energy_err:.3g}")
        if max(wave_err, energy_err) > 1e-9:
            raise ArithmeticError("quadrature and proposed trace disagree")
    # A change to just one angular coefficient breaks the desired relation.
    psi, _ = packet(1, .5, 0, 0, perturb=.01)
    mismatch = abs(psi[3] + 1j*psi[0])
    print(f"Trace mismatch after a 1% perturbation of b = {mismatch:.6g}")
    if mismatch < 1e-4:
        raise ArithmeticError("negative control did not detect the perturbation")


if __name__ == "__main__":
    check()
