"""Can radial position counts predict a Dirac electron's magnetic response?

Python 3.10+, NumPy, SciPy >= 1.12, mpmath. Run scripts/check_bound_density.py
or add --fine for a second discretization. All quadrature, optimization and
sampling results are numerical tests. They are not interval enclosures.

The forward solver makes synthetic data. None of its energies, fields or
spinor components enter the count fit. Units hbar = c = m = 1. The only ion
input to the estimator is a charge ceiling. The tests include a smooth control
that is in the fitting family and deliberately misspecified models.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from math import log, sqrt

import numpy as np
from check_bound import (
    Field,
    assert_close,
    diffuse,
    exact_diffuse,
    fermi,
    g_point,
    shells,
    solve,
    sphere,
)
from mpmath import mp
from scipy.integrate import cumulative_simpson
from scipy.interpolate import CubicSpline, PchipInterpolator
from scipy.optimize import minimize


def primitive(x, y):
    return cumulative_simpson(y, x=x, initial=0)


@dataclass(frozen=True)
class RadialData:
    log_r: np.ndarray
    cdf: np.ndarray

    @classmethod
    def from_pdf(cls, log_r, density):
        mass = primitive(log_r, np.exp(log_r) * density)
        # At the last few grid points quadrature noise can exceed the
        # probability left in the tail. Keep the empirical CDF monotone.
        mass = np.maximum.accumulate(mass)
        return cls(log_r, mass / mass[-1])

    def quantiles(self, fractions):
        vals, idx = np.unique(self.cdf, return_index=True)
        return np.exp(PchipInterpolator(vals, self.log_r[idx])(fractions))

    def discrepancy(self, radii):
        """Kolmogorov distance, checking both sides of every empirical jump."""
        f = PchipInterpolator(self.log_r, self.cdf)(np.log(np.sort(radii)))
        mid = (np.arange(radii.size) + 0.5) / radii.size
        return float(0.5 / radii.size + np.max(abs(f - mid)))


def weight_terms(r, k, length, power):
    """Test the data with a bounded weight. Only this analytic test is differentiated.

    Let Y=k*r/(length^p+r^p)^(1/p), 0<k<=rho, p=1 or 2.
    delta=r*Y'/(1+Y^2), A=r*s/(2*(s+r*c)).
    W=(4/3)*(1/2+sqrt((1-2A/r)^2+(2A)^2)-A').
    These are trial shapes. No assertion that the true ratio has this form.
    """
    v = length**power + r**power
    y = k * r / v ** (1 / power)
    norm = 1 + y * y
    s, c = 2 * y / norm, (1 - y * y) / norm
    delta = 0.5 * s * (length**power / v)
    R = s + r * c
    weight = 4 / 3 * (0.5 + r / R - (s * s + 2 * r * delta) / (2 * R * R))
    return weight, s, c, y


def candidate(log_r, pars):
    """Feasible cone density by quadrature, without solving a Dirac equation."""
    r = np.exp(log_r)
    _, s, c, _ = weight_terms(r, *pars)
    logn = primitive(log_r, 2 * (c - r * s))
    n = np.exp(logn - np.max(logn))
    cdf = RadialData.from_pdf(log_r, n)
    g = 4 / 3 * (0.5 + primitive(log_r, r * n * c)[-1] / primitive(log_r, r * n)[-1])
    return cdf, float(g)


def weight_check(log_r, z, pars):
    """Grid diagnostics for the variation conditions, separate from the proof."""
    w, _, _, y = weight_terms(np.exp(log_r), *pars)
    gamma = sqrt(1 - z * z)
    offset = 4 / 3 * z / gamma * y
    tol = 2e-12
    assert np.min(w) > -tol and np.max(w) <= 4 / 3 * (0.5 + 1 / gamma) + tol
    assert np.min(np.diff(w + offset)) > -tol
    assert np.min(np.diff(offset)) > -tol
    assert np.max(offset) <= 4 / 3 * (1 / gamma - 1) + tol


@dataclass(frozen=True)
class Estimate:
    low: float
    high: float
    raw: float
    distance: float
    parameters: tuple
    trial: float


def from_counts(radii, charge_ceiling, log_r, epsilon):
    """Use only a list of radii, a charge ceiling, grid and CDF error budget.

    The lower and upper tests can be chosen after looking at the data.
    Minimizing over this small family suffices for a feasible pair. No
    claim that a local optimizer finds the unrestricted optimum.
    """
    z = charge_ceiling
    gamma = sqrt(1 - z * z)
    assert gamma >= 0.5
    rho = z / (1 + gamma)
    penalty = 4 / gamma - 2
    short = np.sort(radii)
    if short.size > 8192:
        sub = short.size // 8192
        short = short[sub // 2 :: sub]

    def avg(x, p):
        return np.mean(weight_terms(short, x[0], x[1], p)[0])

    def fit(p, start):
        return minimize(
            avg,
            start,
            args=(p,),
            method="Nelder-Mead",
            bounds=((0.005, rho), (0, 25.0)),
            options={"xatol": 2e-10, "fatol": 1e-15, "maxiter": 300},
        ).x

    pars = [(rho, 0.0, 1)]
    for power in (1, 2):
        for start in ((rho, 0.005), (rho * 0.72, 1.2)):
            k, length = fit(power, start)
            pars.append((float(k), float(length), power))

    # For the lower bound, refine a fit to the shape of the CDF itself.
    # The samples at fixed ranks are the only targets.
    order = np.sort(radii)
    idx = np.linspace(0, order.size - 1, min(513, order.size)).astype(int)
    logq = np.log(order[idx])
    cdf_target = (idx + 0.5) / order.size
    small = log_r[:: max(1, (len(log_r) - 1) // 2048)]

    def score(x, p):
        calc, _ = candidate(small, (x[0], x[1], p))
        return np.max(abs(PchipInterpolator(small, calc.cdf)(logq) - cdf_target))

    for power in (1, 2):
        best = min(
            (a for a in pars if a[2] == power), key=lambda t: score(t[:2], power)
        )
        x = minimize(
            score,
            best[:2],
            args=(power,),
            method="Nelder-Mead",
            bounds=((0.005, rho), (0, 25.0)),
            options={"xatol": 1e-11, "fatol": 1e-13, "maxiter": 300},
        ).x
        pars.append((float(x[0]), float(x[1]), power))

    best_low, high, dist = -np.inf, np.inf, np.inf
    for t in pars:
        weight_check(log_r, z, t)
        ref, g = candidate(log_r, t)
        d = ref.discrepancy(order)
        hi = float(np.mean(weight_terms(radii, *t)[0]))
        lo = g - penalty * d
        if lo > best_low:
            best_low, dist, choice, trial = lo, d, t, g
        high = min(high, hi)
    return Estimate(
        best_low - penalty * epsilon,
        high + penalty * epsilon,
        high,
        dist,
        choice,
        trial,
    )


def synthetic(model: Field, fine):
    log_r = np.linspace(-19, log(89.0), 65537 if fine else 32769)
    ans = solve(model, fine, radii=np.exp(log_r))
    assert ans.radial_density is not None
    coeff = primitive(log_r, np.exp(log_r) * ans.radial_density)[-1]
    assert_close("probability grid", coeff, 1.0, 2e-9)
    return RadialData.from_pdf(log_r, ans.radial_density), ans.g


def count_tests(fine):
    # One fixed upper bound for all models, including light nuclei.
    cap = 0.84
    log_r = np.linspace(-22, log(4096.0), 32769 if fine else 16385)
    n = 262144 if fine else 65536
    input_ranks = (np.arange(n) + 0.5) / n
    rows = [
        shells("point 0.6", 0.6, [(1.0, 0.0)]),
        diffuse(0.2),
        fermi(50, 4.6393, 8193 if fine else 4097, True),
        sphere(0.72, 0.44, "wide ball"),
        shells("two shells", 0.80, [(0.32, 0.08), (0.68, 1.7)]),
    ]
    print("Positions only. Charge ceiling 0.84. Mid-quantile data, N =", n)
    print(
        "Model          g direct        lower         upper     raw W-g       trial-g         KS fit    k,L,p"
    )
    for model in rows:
        data, truth = synthetic(model, fine)
        counts = data.quantiles(input_ranks)
        eps = data.discrepancy(counts)
        assert eps < 0.51 / n
        run = from_counts(counts, cap, log_r, eps)
        k, length, p = run.parameters
        print(
            f"{model.label:12s} {truth:.10f} {run.low:.10f} {run.high:.10f} "
            f"{run.raw - truth: .4e} {run.trial - truth: .4e} {run.distance:.4e}  {k:.7f} {length:.7g} {p}"
        )
        assert run.low - 1e-9 <= truth <= run.high + 1e-9
        if model.label.startswith("k="):
            assert_close("synthetic control", truth, exact_diffuse("0.2")[1], 1e-11)
            assert_close("diffuse parameter", k, 0.2, 1e-5)
            assert_close("diffuse size", length, 2.6, 2e-4)
        if model.label.startswith("point"):
            assert_close("point control", truth, g_point(0.6), 1e-10)
        if model.label == "two shells":
            random = np.random.default_rng(20261216)
            observations = data.quantiles(random.random(n))
            noise = data.discrepancy(observations)
            emp = from_counts(observations, cap, log_r, noise)
            print(
                f"  independent draws, realized CDF error {noise:.6g}, "
                f"range [{emp.low:.9f}, {emp.high:.9f}], raw W {emp.raw:.9f}"
            )
            assert emp.low < truth < emp.high


def optimal_plane(r, slope):
    """Evaluate the local maximum of c+s/r - atan(y)*n'/n.

    Here slope=d(log n)/d(log r), so n'/n=slope/r. The two endpoint
    tests prevent a spurious square root outside the stationary region.
    """
    interior = (slope < 2) & (slope > -2 * r)
    y = np.where(slope < 2, 1.0, 0.0)
    x = r[interior]
    t = slope[interior]
    y[interior] = (2 - t) / (2 * x + np.sqrt(4 * (1 + x * x) - t * t))
    c = (1 - y * y) / (1 + y * y)
    s = 2 * y / (1 + y * y)
    value = c + (s - np.arctan(y) * slope) / r
    return value, y, 1 / (4 * (c + s / r))


def density_minimize(field, knots, order):
    """Primal density calculation with free log-density slopes.

    Take log n = 2*gamma*log r - 2*z*r + h(log r). The derivative of h
    is a cubic spline. Outside the knots it is constant.
    The slope at the left endpoint is bounded to preserve integrability.
    Panel quadrature is split also at every interface of the potential.
    """
    z = field.z
    gamma = sqrt(1 - z * z)
    rho = z / (1 + gamma)
    edges = np.linspace(-11, log(45 / z), knots)
    grid = sorted({-28.0, *edges, log(92 / z), *(log(x) for x in field.cuts)})
    nodes, weights = np.polynomial.legendre.leggauss(order)
    a, b = np.array(grid[:-1])[:, None], np.array(grid[1:])[:, None]
    t = ((a + b) / 2 + (b - a) / 2 * nodes).ravel()
    r = np.exp(t)
    quad = ((b - a) / 2 * weights).ravel() * r
    # Basis for h' and its exact antiderivative from the first knot.
    x = np.clip(t, edges[0], edges[-1])
    spline = CubicSpline(edges, np.eye(knots))
    deriv = spline(x)
    H = spline.antiderivative()(x)
    H += (t - x)[:, None] * deriv
    L = deriv / r[:, None]
    V = -z * np.array([field.profile(float(x)) for x in r]) / r
    base = 2 * gamma * t - 2 * z * r

    def energy(v):
        logn = base + H @ v
        prob = quad * np.exp(logn - np.max(logn))
        prob /= np.sum(prob)
        slope = 2 * gamma - 2 * z * r + deriv @ v
        kinetic, y, inv = optimal_plane(r, slope)
        local = kinetic + V
        level = prob @ local
        grad = H.T @ (prob * (local - level)) - L.T @ (prob * np.arctan(y))
        clipped = np.minimum(y, rho)
        g = 4 / 3 * (0.5 + prob @ ((1 - clipped**2) / (1 + clipped**2)))
        return level, g, grad, prob * inv

    v = np.zeros(knots)
    # A positive approximation to the Hessian. Backtracking always checks
    # the actual scalar functional. No wave function or target energy.
    for iteration in range(64):
        E, g, grad, curvature = energy(v)
        matrix = L.T @ (curvature[:, None] * L)
        matrix += np.eye(knots) * 1e-19
        step = np.clip(np.linalg.solve(matrix, -grad), -8, 8)
        expected = -grad @ step
        if expected <= 0:
            step = -grad / np.diag(matrix)
            step = np.clip(step, -2, 2)
            expected = -grad @ step
        if expected < 1e-23 or (np.max(abs(grad)) < 1e-12 and iteration >= 12):
            break
        scale = 1.0
        while scale > 1e-10:
            trial = v + scale * step
            trial = np.clip(trial, 0, 2 * (1 - gamma) + 2 * z * np.exp(edges))
            trial[0] = min(trial[0], 2 * (1 - gamma))
            if energy(trial)[0] <= E - 0.1 * scale * expected + 5e-16:
                v = trial
                break
            scale /= 2
        else:
            break
    E, g, grad, _ = energy(v)
    return E, g, iteration, np.linalg.norm(grad, np.inf)


def energy_tests(fine):
    print("Scalar energy minimization (no input level or amplitudes)")
    print(
        "Case          knots   iterations   E/m                   E-Eref       g-gref  |gradient|_inf"
    )
    for model in [
        shells("point", 0.6, [(1.0, 0.0)]),
        diffuse(0.2),
        fermi(50, 4.6393, 4097, True),
        sphere(0.72, 0.44, "wide ball"),
        shells("two shells", 0.80, [(0.32, 0.08), (0.68, 1.7)]),
    ]:
        ans = solve(model, fine)
        for n in (65, 129, 257) if fine else (65, 129):
            E, g, it, grad = density_minimize(model, n, 16 if fine else 12)
            print(
                f"{model.label:12s} {n:4d}    {it:3d}         {E:.13f}   {E - ans.energy: .3e}  {g - ans.g: .3e} {grad:.3g}"
            )
            assert E - ans.energy >= -3e-12
            assert (
                9 * sqrt(1 - model.z**2) * (g - ans.g) ** 2
                <= 32 * model.z**2 * (E - ans.energy) + 1e-11
            )
        assert it < 63 and grad < 1e-9
        assert abs(E - ans.energy) < (1e-10 if fine else 5e-9)
        assert abs(g - ans.g) < (1e-9 if fine else 1e-8)


def density_inverse_noise():
    """Ill conditioning of the exact source inverse on perturbed data.

    A true point solution is multiplied by 1+epsilon*sin(k(r-1)).
    The noisy curve need not come from any physical ion. Use analytic
    derivatives at 55 decimal places, not a noisy finite difference.
    """
    with mp.workdps(55):
        z = mp.mpf(3) / 5
        gamma = mp.sqrt(1 - z * z)
        eps = mp.mpf("1e-8")
        # Dividing by the total mass shifts the probability by at most
        # eps/(1-eps) in total variation. This guarantee is for positionG.
        robust = 4 * (mp.mpf(1) / 2 + 1 / gamma) * eps / (3 * (1 - eps))
        print(
            "Point source z=0.6, relative density ripple 1e-8; positionG error <=",
            mp.nstr(robust, 9),
        )
        print("Wave number       inferred enclosed charge at one Compton length")
        for k in (0, 1, 10, 100, 1000, 10000):

            def log_density(x, k=k):
                return (
                    2 * gamma * mp.log(x)
                    - 2 * z * x
                    + mp.log1p(eps * mp.sin(k * (x - 1)))
                )

            def angle(x):
                slope = mp.diff(log_density, x)
                return mp.atan(
                    (2 / x - slope) / (2 + mp.sqrt(4 + (2 / x) ** 2 - slope**2))
                )

            def field(x):
                theta = angle(x)
                return mp.diff(angle, x) + mp.cos(2 * theta) + mp.sin(2 * theta) / x

            charge = -mp.diff(field, mp.one)
            print(f"{k:10d}       {mp.nstr(charge, 18)}")
            if k == 0:
                assert abs(charge - z) < mp.mpf("1e-45")
                assert abs(field(mp.one) - z - gamma) < mp.mpf("1e-45")
            if k == 1000:
                assert abs(charge - z) > 1
            if k == 10000:
                assert abs(charge - z) > 1000


def tin_resolution(fine):
    """A noiseless discretization test, not a prediction of sampling precision."""
    model = fermi(50, 4.6393, 8193 if fine else 4097, True)
    data, truth = synthetic(model, fine)
    n = 2 ** (21 if fine else 20)
    counts = data.quantiles((np.arange(n) + 0.5) / n)
    eps = data.discrepancy(counts)
    assert eps < 0.51 / n
    run = from_counts(
        counts, 0.84, np.linspace(-22, log(4096.0), 32769 if fine else 16385), eps
    )
    # Only after the fit is frozen, subtract the point value for comparison.
    point = g_point(model.z)
    print(
        f"Tin model: {n} deterministic quantiles. Subtract point g only after the fit."
    )
    print("Finite-size shift x 10^6: numerical lower, direct, numerical upper, raw W")
    print(
        " ".join(
            f"{1e6 * (v - point):.7f}" for v in (run.low, truth, run.high, run.raw)
        )
    )
    print(
        f"observed CDF interpolation error {eps:.8g}; fit discrepancy {run.distance:.8g}"
    )
    assert point < run.low < truth < run.high


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("--fine", action="store_true")
    fine = cli.parse_args().fine
    energy_tests(fine)
    density_inverse_noise()
    count_tests(fine)
    tin_resolution(fine)
