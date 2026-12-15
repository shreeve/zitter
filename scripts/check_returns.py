"""Check the first field-line return and its mass ambiguity.

Run with NumPy. Compare the two homogeneous coordinates up to phase,
including on the third axis. All currents use four-component columns.
The angular grid tests sample paths, while the Lean results cover all times.
"""

from math import prod

import numpy as np

from check_spots import ALPHA, circle, column, speed_deficit_root, velocity
from check_tracks import direction, quadrature, sphere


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


def monomial_weight(k, j):
    # Includes the common 1/pi in the spinor used by these numerical tests.
    num = prod(range(1, 2*(k-j), 2)) * prod(range(2, 2*j+1, 2))
    return num/prod(range(1, 2*k+2, 2))


def power_pair(k, i, j, ratio, amplitude, m, time, position):
    x, y, z = position
    u, v = sphere(position)
    seed = np.array([1+1j*z, 1j*x-y]) / (np.pi * (1+x*x+y*y+z*z)**1.5)
    phase = np.exp(1j*m*time)
    return amplitude*np.concatenate([seed*u**(k-i)*(v/ratio)**i/phase,
                                     seed*u**(k-j)*(v/ratio)**j*phase])


def four_current(psi):
    return np.r_[np.vdot(psi, psi).real, (psi.conj() @ (ALPHA @ psi).T).real]


def check_charge():
    xyz, dv = quadrature()
    errors, controls = [], []
    count = 0
    for k in range(1, 7):
        for j in range(k+1):
            psi = power_pair(k, j, j, 1., 1., 0., 0., xyz)
            weight = (abs(psi[:2])**2).sum(axis=0) @ dv
            errors.append(abs(weight/monomial_weight(k, j)-1))
    print(f"Spatial weights, worst relative error {max(errors):.2e}")
    if max(errors) > 1e-10:
        raise ArithmeticError("Monomial quadrature failed")
    errors.clear()
    for k in range(2, 7):
        coeffs = np.array([monomial_weight(k, j) for j in range(k+1)])
        for n in range(1, k):
            # For n vs k the lower degree pair can share either endpoint.
            for ii, jj in ((0, n), (k-n, k)):
                a, b = (n, k) if ii == 0 else (0, k-n)
                ratio = (coeffs[b]/coeffs[a])**(1/(2*(b-a)))
                radius = np.sqrt(1+ratio**2)-ratio
                period = 2*np.pi*radius
                weights = coeffs / ratio**(2*np.arange(k+1))
                amplitude = 1/np.sqrt(weights[0]+weights[k])
                # The two columns have the very same amplitude. Check both
                # integrals independently against one using physical volume.
                modes = ((ii, jj, n*np.pi/period), (0, k, k*np.pi/period))

                def waves(t, x):
                    return [power_pair(k, i, j, ratio, amplitude, m, t, x)
                            for i, j, m in modes]

                for wave in waves(0.43, xyz):
                    errors.append(abs((abs(wave)**2).sum(axis=0) @ dv - 1))
                for t in np.linspace(-0.31, 0.87, 9)*period:
                    # Sample arbitrary points on the moving field line.
                    for angle in (-2.8, -1., 0.2, 1.7):
                        u = np.exp(1j*angle)/np.sqrt(1+ratio**2)
                        v = u*ratio*np.exp(-2j*np.pi*t/period)
                        x = np.array([u.real, u.imag, v.imag])/(1+v.real)
                        slow, fast = waves(t, x)
                        J, K = four_current(slow), four_current(fast)
                        errors.extend((np.linalg.norm(J-K)/J[0], speed_deficit_root(slow),
                                       speed_deficit_root(fast)))
                        # Density also agrees when the moving probe is absent.
                        off = [four_current(p) for p in waves(t+period/7, x)]
                        errors.append(abs(off[0][0]-off[1][0])/J[0])
                        # One speed measured at the original point resolves
                        # every candidate without knowing its sign.
                        delay = period/(4*k)
                        for p, (_, _, mass) in zip(waves(t+delay, x), modes):
                            v_obs = np.linalg.norm(velocity(p))
                            estimate = np.arccos(np.clip(v_obs, 0., 1.))/(2*delay)
                            errors.append(abs(estimate/mass-1))
                # Change the modulus by 1%, renormalize, and retest density.
                r = 1.01*ratio
                R = np.sqrt(1+r*r)-r
                W = coeffs/r**(2*np.arange(k+1))
                readings = [four_current(power_pair(k, i, j, r, 1/np.sqrt(W[i]+W[j]),
                                                     m, 0., circle(R, 0., 0.)))[0]
                            for i, j, m in modes]
                mismatch = readings[0]/readings[1]-1
                expected = ((W[0]-W[ii])+(W[k]-W[jj])) / (W[ii]+W[jj])
                # Weight disparities grow with degree. Check the sign and size
                # rather than assuming a 1% displacement has a fixed effect.
                if expected == 0 or abs(mismatch/expected-1) > 1e-6:
                    raise ArithmeticError("Perturbed normalized density gap is incorrect")
                controls.append(abs(mismatch))
                count += 1
                if k == 2:
                    x = circle(radius, 0., 0.)
                    speeds = [np.linalg.norm(velocity(p)) for p in waves(period/4, x)]
                    print(f"|z|^2 = {ratio**2:.8f}, radius {radius:.8f}, stationary "
                          f"probe speeds {speeds[0]:.6f} and {speeds[1]:.6f}")
                    errors.extend([speeds[0], abs(speeds[1]-1)])
    print(f"{count} matched tori, worst error {max(errors):.2e}, "
          f"smallest relative mismatch after perturbation {min(controls):.2e}")
    if max(errors) > 1e-10 or min(controls) < 1000*max(errors):
        raise ArithmeticError("Charge, current or fixed-probe control failed")


if __name__ == "__main__":
    check_circles()
    check_shifted_powers()
    check_charge()
