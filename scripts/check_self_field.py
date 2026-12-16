"""Numerical cross-check of the negative-frequency Maxwell--Dirac branch.

Run with Python, NumPy and SciPy. Units m = c = hbar = 1, g = q^2/(4 pi).
The only experimental input is the fine-structure constant from CODATA 2022,
https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf . No mass or
magnetic moment is fitted. See paper/self-field.tex for the rescaling.
This is a truncated boundary-value calculation, not a proof of existence.
"""

from dataclasses import dataclass
from math import sqrt

import numpy as np
from numpy.polynomial.legendre import Legendre, leggauss
from scipy.integrate import simpson, solve_bvp

ALPHA = 1 / 137.035999177
PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])


def radial_seed(r):
    """Solve the limiting radial equations, with the eigenvalue fixed at -1/2."""

    def ode(x, y):
        f, phi, df, dp = y
        return np.vstack([df, dp, (1-2*phi)*f - 2*df/x, -f*f - 2*dp/x])

    def boundary(u, v):
        return np.array([u[2] - r[0]*(1-2*u[1])*u[0]/3, u[3] + r[0]*u[0]**2/3,
                         v[0], v[3] + v[1]/r[-1]])

    f, phi = 0.8 / np.cosh(r/1.6), 2 / np.sqrt(r*r+3)
    y = np.array([f, phi, -f*np.tanh(r/1.6)/1.6, -phi*r/(r*r+3)])
    seed = solve_bvp(ode, boundary, r, y, tol=2e-9, max_nodes=8000)
    if not seed.success or seed.y[0, 0] < 0.1 or min(seed.y[0]) < -1e-7:
        raise ArithmeticError("Missing the nonzero, nodeless radial solution")
    return seed


@dataclass
class Result:
    charge_scale: float
    direct: float
    identity: float
    energy_units: float
    virial_error: float
    radius: float
    ball: float
    speed: float


class Axis:
    """Even, axisymmetric, definite Jz=1/2 profile. The azimuth is implicit.

    In y = eps*x the two lower slots are (f, h exp(i azimuth)), the upper
    pair -i eps (u, v exp(i azimuth)). Scalar potential phi and azimuthal
    vector potential A solve separate Poisson equations. The temporal
    frequency is -sqrt(1-eps^2). We eliminate only the upper two slots.
    """

    def __init__(self, order):
        # Even scalar harmonics, even m=1, even scalar, odd m=1.
        even = np.arange(0, order+1, 2)
        self.degrees = (even, even[1:], even, np.arange(1, order+2, 2))
        self.ell = np.concatenate(self.degrees)
        self.size = len(self.ell)
        self.cuts = np.cumsum([len(deg) for deg in self.degrees])[:-1]
        t, weights = leggauss(max(12, 2*order+4))
        self.weights = weights/2
        self.grid = self.angular(t)
        self.projections = [
            (b.T*self.weights) / (self.weights @ (b*b))[:, None] for b, _ in self.grid[2]
        ]

    def angular(self, t):
        """Functions and derivatives with respect to t = cos(theta)."""
        s = np.sqrt(1-t*t)
        basis = []
        for ell, m in zip(self.degrees, (0, 1, 0, 1)):
            values, derivs = [], []
            for k in ell:
                p = Legendre.basis(k)
                if m == 0:
                    values.append(p(t))
                    derivs.append(p.deriv()(t))
                else:
                    values.append(s*p.deriv()(t))
                    derivs.append(-t/s*p.deriv()(t) + s*p.deriv(2)(t))
            basis.append((np.array(values).T, np.array(derivs).T))
        return t[:, None], s[:, None], basis

    def fields(self, r, y, grid):
        """Return the fields and their z and cylindrical radial derivatives."""
        t, s, basis = grid
        for (b, db), coef, slope in zip(basis, np.split(y[:self.size], self.cuts),
                                       np.split(y[self.size:], self.cuts)):
            dr, dt = b @ slope, db @ coef
            yield b @ coef, t*dr + s*s*dt/r, s*dr - s*t*dt/r

    def compute(self, r, y, tau, sources=False, grid=None):
        grid = self.grid if grid is None else grid
        rho = grid[1]*r  # cylindrical radius
        (f, fz, fr), (h, hz, hr), (phi, pz, pr), (a, az, ar) = self.fields(r, y, grid)
        shift = phi - 1/(1+sqrt(1-tau))
        den = 2 + tau*shift
        if den.min() <= 0:
            raise ArithmeticError("Singular upper-block elimination")
        u = (fz + hr + h/rho - tau*a*h)/den
        v = (fr - hz + tau*a*f)/den
        density = f*f + h*h + tau*(u*u + v*v)
        current = 2*(v*f - u*h)
        if not sources:
            return f, h, u, v, phi, a, density, current
        # Right sides of the four Laplace equations. The tau terms include
        # both the magnetic field and the derivative of the Dirac denominator.
        lap = -den*shift + tau**2*a*a
        rhs = (lap*f + tau*(pz*u + pr*v - (ar+a/rho)*f + az*h),
               lap*h + tau*(pr*u - pz*v + az*f + (ar-a/rho)*h),
               -density, -current)
        return np.vstack([proj @ value for proj, value in zip(self.projections, rhs)])

    def solve(self, r, seed, eps, tol):
        n, ell, tau = self.size, self.ell, eps**2
        if seed.y.shape[0] == 4:
            f, p, df, dp = seed.sol(r)
            y = np.zeros((2*n, len(r)))
            y[0], y[n] = f, df
            y[self.cuts[1]], y[n+self.cuts[1]] = p, dp
            # Leading azimuthal vector potential is sin(theta) phi'/2.
            y[self.cuts[2]] = dp/2
            y[n+self.cuts[2]] = -(f*f + 2*dp/r)/2
        else:
            y = seed.sol(r)

        def ode(x, state):
            k = ell[:, None]
            rhs = self.compute(x, state, tau, sources=True)
            return np.vstack([state[n:], rhs + k*(k+1)*state[:n]/x**2 - 2*state[n:]/x])

        def boundary(left, right):
            # Match regular solid harmonics plus the first source correction
            # at the inner edge. Use vacuum multipoles for the two outer fields.
            source = self.compute(r[:1], left[:, None], tau, sources=True)[:, 0]
            origin = left[n:] - ell*left[:n]/r[0] - r[0]*source/(2*ell+3)
            tail = right[n:] + (ell+1)*right[:n]/r[-1]
            tail[:self.cuts[1]] = right[:self.cuts[1]]
            return np.r_[origin, tail]

        sol = solve_bvp(ode, boundary, r, y, tol=tol, max_nodes=16000)
        if not sol.success or sol.y[0, 0] < 0.1:
            raise ArithmeticError(sol.message)
        return sol

    def observables(self, sol, eps):
        tau = eps**2
        w = sqrt(1-tau)
        r = np.linspace(sol.x[0], sol.x[-1], 8193)
        f, h, u, v, phi, a, density, current = self.compute(r, sol.sol(r), tau)

        def integrate(z, x=r):
            val = self.weights @ z
            return simpson(val*x*x, x=x) + x[0]**3*val[0]/3

        norm = integrate(density)
        up = tau*integrate(u*u+v*v)/norm
        down = integrate(h*h + tau*v*v)/norm
        arm = r*self.grid[1]
        moment = integrate(arm*current)/norm
        interaction = tau*integrate(phi*density - tau*current*a)/norm
        correction = tau*integrate(arm*(phi*current-density*a))/norm
        # Evaluate 1-w without subtracting two nearly equal numbers.
        excess = (tau/(1+w) - down + correction)/w
        speed = eps*sqrt(integrate(np.divide(current**2, density,
                            out=np.zeros_like(current), where=density > 0))/norm)
        radius = (2/eps)*sqrt(integrate(r*r*density)/norm)
        if r[0] >= eps/2:
            raise ArithmeticError("Inner cut exceeds the test radius")
        x = np.linspace(r[0], eps/2, 257)
        central = integrate(self.compute(x, sol.sol(x), tau)[6], x=x)/norm
        return Result(norm, -moment-1, excess, (1-2*up)*excess-2*up,
                      1-2*up-interaction/2-w, radius, central, speed)

    def cartesian_residuals(self, sol, eps):
        """Test the original four first-order equations and both Poisson
        equations off the angular grid. Use Cartesian five-point differences,
        retaining the azimuthal phase. Reversing the current is a control.
        """
        tau = eps**2
        step = 0.002
        points = np.array([[0.4, 0.2, 0.3], [-0.9, 0.4, -0.7], [1.5, -1.1, 0.4],
                           [0.2, 0.9, 2.1], [2.1, 1.3, -2.4], [-3.5, -2.8, 3.6]])

        def sample(pts):
            x, y, z = pts.T
            r = np.linalg.norm(pts, axis=1)
            phase = (x+1j*y)/np.hypot(x, y)
            # Use the diagonal of the angle-by-radius matrix for paired points.
            grid = self.angular(z/r)
            f, h, u, v, phi, a = [p.diagonal() for p in
                self.compute(r, sol.sol(r), tau, grid=grid)[:6]]
            return np.array([-1j*u, -1j*phase*v, f, phase*h, phi,
                             -phase.imag*a, phase.real*a, 0*a])

        field = sample(points)
        upper, lower = field[:2], field[2:4]
        phi, vec = field[4], field[5:]
        shift = phi - 1/(1+sqrt(1-tau))
        du, dl = np.zeros_like(upper), np.zeros_like(lower)
        lap = np.zeros_like(field[4:])
        for axis, sigma in zip(np.eye(3), PAULI):
            a, b, c, d = (sample(points+k*step*axis) for k in (-2, -1, 1, 2))
            gradient = (a-8*b+8*c-d)/(12*step)
            lap += (-a+16*b-30*field+16*c-d)[4:]/(12*step**2)
            kinetic = -1j*gradient[:4] - tau*(axis @ vec)*field[:4]
            du += sigma @ kinetic[:2]
            dl += sigma @ kinetic[2:]
        density = np.sum(abs(lower)**2+tau*abs(upper)**2, axis=0)
        j = np.array([-2*np.sum(upper.conj()*(p @ lower), axis=0).real for p in PAULI])
        dirac = max(np.max(abs(du-shift*lower)), np.max(abs(dl-(2+tau*shift)*upper)))
        maxwell = max(np.max(abs(-lap[0]-density)), np.max(abs(-lap[1:]-j)))
        wrong_sign = np.max(abs(-lap[1:]+j))
        return dirac, maxwell, wrong_sign


def at_coupling(model, r, seed, tol):
    norm = simpson((seed.x*seed.y[0])**2, x=seed.x)
    for _ in range(5):
        eps = ALPHA/norm
        sol = model.solve(r, seed, eps, tol)
        obs = model.observables(sol, eps)
        if abs(eps*obs.charge_scale/ALPHA-1) < 5e-11:
            return eps, sol, obs
        norm, seed = obs.charge_scale, sol
    raise ArithmeticError("Could not match the target coupling")


def check():
    print("eps         coupling    moment excess      excess/eps^4   energy units excess")
    r = np.linspace(0.0002, 30, 420)
    model = Axis(4)
    seed = radial_seed(r)
    for eps in (0.2, 0.1, 0.05, 0.025):
        sol = model.solve(r, seed, eps, 3e-10)
        obs = model.observables(sol, eps)
        print(f"{eps:<11g} {eps*obs.charge_scale:.8f}  {obs.identity:+.8e}    "
              f"{obs.identity/eps**4:+.8f}    {obs.energy_units:+.8e}")
        if abs(obs.virial_error) > 2e-10 or abs(obs.direct-obs.identity) > 1e-8:
            raise ArithmeticError("Virial or magnetic identity failed")

    print(f"\nTarget coupling {ALPHA:.12f}")
    print(" L  nodes      direct excess    identity excess   energy units    "
          "Dirac err    Maxwell err   control")
    results = []
    for order, outer, inner, tol in ((2, 26, 0.00031, 5e-10), (4, 30, 0.0002, 1e-10),
                                     (6, 34, 0.0001, 3e-11)):
        r = np.linspace(inner, outer, 420)
        model = Axis(order)
        eps, sol, obs = at_coupling(model, r, radial_seed(r), tol)
        dirac, maxwell, control = model.cartesian_residuals(sol, eps)
        print(f"{order:2} {len(sol.x):5}     {obs.direct:+.6e}    {obs.identity:+.6e}    "
              f"{obs.energy_units:+.6e}    {dirac:.2e}     {maxwell:.2e}    {control:.2e}")
        if not (max(dirac, maxwell) < 1e-6 and control > 1e-2):
            raise ArithmeticError("Cartesian equation or reversed-current control failed")
        if not (abs(obs.virial_error) < 1e-10 and 0 < obs.ball < 1/200000000
                and obs.radius**2 > 1312200 and 0 < obs.speed**2 < 1/140000):
            raise ArithmeticError("Profile fails a stationary bound")
        results.append(obs)
    if abs(obs.direct-obs.identity) > 5e-13 or max(
            abs(coarser.identity-obs.identity) for coarser in results[:-1]) > 1e-13:
        raise ArithmeticError("Moment calculation did not agree under refinement")
    print(f"eps = {eps:.10g}, rms radius/r0 = {obs.radius:.5f}, "
          f"central ball fraction = {obs.ball:.6g}, rms speed/c = {obs.speed:.6g}")
    print("All values are numerical estimates. Errors are sampled residuals, "
          "not certified error bounds.")


if __name__ == "__main__":
    check()
