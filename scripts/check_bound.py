"""Independent numerical tests of the static one-electron results in Bound*.

Run with Python 3.10+, NumPy, SciPy and mpmath. No Lean output, measured g
or measured hyperfine splitting is used. Values are numerical diagnostics,
not rigorous enclosures. The last test deliberately violates charge positivity.
See paper/bound.tex for the definitions, external inputs and limitations.
"""

from argparse import ArgumentParser
from collections.abc import Callable
from dataclasses import dataclass
from itertools import pairwise
from math import asin, atan2, cos, exp, log, pi, sin, sqrt

import numpy as np
from mpmath import mp
from scipy.integrate import quad, solve_ivp
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
from scipy.special import expit, roots_legendre

# CODATA 2022 central values, NIST allascii.txt, natural unit of length in fm.
INV_ALPHA = 137.035999177
COMPTON = 386.15926744

# Z, rms radius in fm, Fermi G_N from Yerokhin, Keitel and Harman,
# arXiv:1310.0200, Table 1. Eq. (5) gives the static shift.
IONS = [
    (6, 2.4703, 1.005),
    (14, 3.1223, 1.0237),
    (83, 5.5211, 1.2023),
    (92, 5.8569, 1.1689),
]


@dataclass(frozen=True)
class Field:
    label: str
    z: float  # total coupling
    core: float  # coupling in an atom at the origin
    profile: Callable[[float], float]  # -r V(r)/z
    cuts: tuple[float, ...] = ()  # radii at which the formula changes
    # RMS, cube mean and M3/M2 for the infinite Fermi density, all in fm.
    radii: tuple[float, float, float] | None = None


def shells(name: str, z: float, charges: list[tuple[float, float]]) -> Field:
    """(fractional charge, radius) pairs, in units m_e = 1."""
    assert abs(sum(w for w, _ in charges) - 1) < 1e-14
    core = sum(w for w, radius in charges if radius == 0)
    cuts = tuple(sorted({radius for _, radius in charges if radius > 0}))

    def profile(r):
        return sum(w * (1 if r >= radius else r / radius) for w, radius in charges)

    return Field(name, z, z * core, profile, cuts)


def sphere(z: float, radius: float, name: str = "sphere") -> Field:
    def profile(r):
        x = r / radius
        return x * (3 - x * x) / 2 if x < 1 else 1.0

    return Field(name, z, 0, profile, (radius,))


def fermi(
    Z: int,
    rms: float,
    points: int,
    exact_rms: bool = False,
    *,
    diffuseness: float = 2.3 / (4 * log(3)),
) -> Field:
    """Compare the usual c^2 formula (arXiv:2607.00554 Eq. 2) to an rms fit."""
    a = diffuseness
    r = np.linspace(0, 2 * rms + 40 * a, points)

    def moments(c):
        h = expit((c - r) / a)
        return tuple(CubicSpline(r, r**j * h).antiderivative() for j in (1, 2, 4))

    def mass_error(c):
        _, m2, m4 = moments(c)
        return m4(r[-1]) / m2(r[-1]) - rms**2

    center = (
        brentq(mass_error, 0, 2 * rms)
        if exact_rms
        else sqrt((5 * rms * rms - 7 * pi * pi * a * a) / 3)
    )
    m1, m2, _ = moments(center)
    norm = m2(r[-1])
    # Integrate Poisson's equation (equivalently sum the shell potentials).
    values = (m2(r) + r * (m1(r[-1]) - m1(r))) / norm
    spline = CubicSpline(r / COMPTON, values)
    end = r[-1] / COMPTON

    def profile(x):
        return 1.0 if x >= end else float(spline(x))

    # New integrands, infinite domain and adaptive quadrature, independent
    # of the spline and truncation used to construct the potential above.
    def integral(n):
        return quad(
            lambda x: x**n * expit((center - x) / a),
            0,
            np.inf,
            epsrel=2e-13,
            epsabs=1e-13,
        )[0]

    m2_inf, m4_inf, m5_inf = map(integral, (2, 4, 5))
    radii = (sqrt(m4_inf / m2_inf), (m5_inf / m2_inf) ** (1 / 3), m5_inf / m4_inf)
    if exact_rms:
        assert_close(f"Fermi RMS at Z={Z}", radii[0], rms, 2e-9)
    return Field(
        f"Fermi {Z}", Z / INV_ALPHA, 0, profile, (center / COMPTON, end), radii
    )


def diffuse(k: float) -> Field:
    """Exact extended charge from BoundDiffuse, rescaled to m = 1."""
    mass = (1 + k * k) / (2 * k)

    def profile(r):
        t = r / mass
        return (1 + k * k) * t * (1 + t) / ((1 + k * k) * t * t + 2 * t + 1)

    return Field(f"k={k:g}", 4 * k / (1 + k * k), 0, profile)


def g_point(z: float) -> float:
    return (2 / 3) * (1 + 2 * sqrt(1 - z * z))


def h_point(z: float) -> float:
    gamma = sqrt(1 - z * z)
    return z**3 / (gamma * (2 * gamma - 1))


def assert_close(name, a, b, tolerance):
    if not abs(a - b) <= tolerance:
        raise AssertionError(f"{name}: {a:.16g} vs {b:.16g}, tol {tolerance:g}")


@dataclass
class Outcome:
    energy: float
    g: float
    h: float
    dg: float
    ceiling: float
    loss_g: float  # 1 - squared overlap with g-matched ion
    loss_z: float  # same, with Z held fixed
    tv: float  # total variation at fixed Z
    budget: float  # relative magnetic binding effect lost
    core_fraction: float  # normalized point-probe signal
    velocity_defect: float
    z: float
    de: float
    shift: float
    shift_direct: float
    state_bound: float
    radial_density: np.ndarray | None = None

    def report(self, label):
        print(
            f"{label:12s} {self.energy:.10f} {self.g:.12f} {self.dg:11.4e} "
            f"{self.h:12.6e} {self.core_fraction:.8f} {self.loss_g:11.4e} "
            f"{self.tv:11.4e} {2 * self.budget:11.4e}"
        )


def quadrature(left, right, cuts, order):
    """Gauss-Legendre panels in log(z r), split at interfaces."""
    edges = [left, *[x for x in cuts if left < x < right], right]
    grid = []
    for a, b in pairwise(edges):
        grid.extend(np.linspace(a, b, max(1, int(np.ceil((b - a) * 3))) + 1)[:-1])
    grid = np.asarray(grid + [right])
    t, w = roots_legendre(order)
    half = np.diff(grid)[:, None] / 2
    return ((grid[:-1, None] + half * (1 + t)).ravel(), (half * w).ravel())


def solve(
    field: Field,
    fine: bool = False,
    positive: bool = True,
    *,
    radii: np.ndarray | None = None,
):
    """Shoot in phase and log amplitude, independent of the Lean estimates.

    With angle phi=atan(Q/P) the two dependent variables are phi/z and
    log(sqrt(P^2+Q^2)). The eigenparameter is eta=(1-E)/z^2. This keeps
    matching well scaled for small charges. Integrate from each endpoint
    to z*r=1 and enforce continuity. Work in electron Compton units.
    """
    z = field.z
    lo, hi = (-49, log(130)) if fine else (-39, log(92))
    rtol = 5e-14 if fine else 5e-13
    cuts = sorted({log(z * r) for r in field.cuts} | {log(a) for a in (5, 12, 30, 72)})
    core_angle = asin(field.core) / (2 * z)

    def propagate(eta, left, collect):
        start = lo if left else hi
        k = sqrt(eta * (2 - z * z * eta))
        phi_inf = atan2(z * k, 1 - z * z * eta) / 2
        start_angle = core_angle if left else phi_inf / z + (k - 1) / (2 * k * exp(hi))
        state = np.array([start_angle, 0.0])

        def ode(x, y):
            t = exp(x)
            r = t / z
            phi = z * y[0]
            v = sin(2 * phi)
            return (
                field.profile(r) + t * (2 * (sin(phi) / z) ** 2 - eta) - v / z,
                cos(2 * phi) - r * v,
            )

        between = [x for x in cuts if min(start, 0) < x < max(start, 0)]
        steps = [start, *sorted(between, reverse=not left), 0]
        parts = []
        for beg, end in pairwise(steps):
            sol = solve_ivp(
                ode,
                (beg, end),
                state,
                method="DOP853",
                dense_output=collect,
                rtol=rtol,
                atol=rtol / 10,
                max_step=min(0.27 if fine else 0.44, 1.4 / exp(max(beg, end))),
            )
            if not sol.success:
                raise ArithmeticError(sol.message)
            state = sol.y[:, -1]
            if collect:
                parts.append((min(beg, end), max(beg, end), sol.sol))
        return state, parts

    def mismatch(eta):
        return propagate(eta, True, False)[0][0] - propagate(eta, False, False)[0][0]

    # A first root, on the branch with positive upper component, is required.
    start = 1 / (1 + sqrt(1 - z * z))
    val = mismatch(start)
    direction = 1 if val > 0 else -1
    for factor in (0.00001, 0.01, 0.12, 0.35, 0.65, 0.85, 0.95):
        end = start * (1 + direction * factor)
        if mismatch(end) * val <= 0:
            break
    else:
        raise ArithmeticError(f"{field.label}: cannot bracket the ground state")
    eta = brentq(mismatch, min(start, end), max(start, end), xtol=6e-16, rtol=2e-15)
    energy = 1 - eta * z**2
    left, right = (propagate(eta, k, True) for k in (True, False))
    assert_close("matching", left[0][0], right[0][0], 2e-11)

    def amplitudes(grid):
        data = np.full((2, grid.size), np.nan)
        for (_, offset), parts in (left, right):
            for beg, end, sol in parts:
                sel = (grid >= beg) & (grid <= end)
                if np.any(sel):
                    data[:, sel] = sol(grid[sel])
                    data[1, sel] -= offset
        assert np.all(np.isfinite(data))
        phi, norm = z * data[0], np.exp(data[1])
        # No unwrapping ambiguities and no radial nodes.
        assert np.max(np.abs(phi)) < pi / 2
        return norm * np.cos(phi), norm * np.sin(phi)

    def normalized(p, q, w):
        n = np.sqrt(np.dot(w, p * p + q * q))
        return p / n, q / n

    def reference(a, r, w):
        gamma = sqrt(1 - a * a)
        p0 = np.exp(gamma * np.log(z * r) - a * r)
        return normalized(p0, p0 * a / (1 + gamma), w)

    def result_grid(extra=()):
        x, w = quadrature(lo, hi, sorted({*cuts, 0.0, *extra}), 14 if fine else 10)
        r = np.exp(x) / z
        w *= r
        return x, w, r, *normalized(*amplitudes(x), w), *reference(z, r, w)

    x, w, r, p, q, p0, q0 = result_grid()
    # Split the integral of the absolute difference at its sign change.
    relative = (p * p + q * q) / (p0 * p0 + q0 * q0) - 1
    indices = np.flatnonzero(relative[1:] * relative[:-1] < 0)
    if len(indices) and np.max(np.abs(relative)) > 1e-9:
        extra = []
        for idx in indices[:4]:
            # Local interpolation in log radius gives a quadrature break.
            root = x[idx] - relative[idx] * (x[idx + 1] - x[idx]) / (
                relative[idx + 1] - relative[idx]
            )
            extra.append(float(root))
        x, w, r, p, q, p0, q0 = result_grid(extra)
    density, flow = p * p + q * q, 2 * p * q
    speed = flow / density
    g = 4 * np.dot(w, r * flow) / 3
    # A second calculation from the independently integrated scalar density
    # resolves small finite-size shifts without subtracting numbers near 2.
    gamma = sqrt(1 - z * z)
    dg = 4 / 3 * np.dot(w, z * z / (1 + gamma) * density - 2 * q * q)
    u = gamma + 0.75 * dg
    a = sqrt((1 - u) * (1 + u))
    # Independent shooting result for the shift in total energy. Use the
    # exact factorization of the reduced shift to avoid subtracting the two
    # leading finite-size terms when they agree to many figures.
    de = z * z * (start - eta)
    shift_direct = dg - (4 / 3) * (1 + 2 * gamma) * de
    b = 0.75 * dg
    missed = z * np.array([1 - field.profile(float(t)) for t in r])
    omega = np.dot(w, missed * flow)
    spread = (1 + u) / a * np.dot(w, (q - a * p / (1 + u)) ** 2)
    shift = (
        -(4 / 3)
        * (
            (2 * gamma - 1) * b**2
            + (1 + 2 * gamma) * ((z - a) ** 2 + 2 * (z * spread + omega))
        )
        / (1 + 2 * u)
    )
    state_bound = (19 - 11 * gamma) / 6 * ((1 + 2 * u) * de - b) / (2 * (1 - gamma))
    assert_close("reduced g shift vs direct", shift, shift_direct, 3e-11 * z * z)
    assert_close("virial identity", g, g_point(z) + dg, 2e-10)
    h = np.dot(w, flow / (2 * r * r))
    # Analytic leading integral below the inner cutoff for a nonzero atom.
    if field.core > 0:
        pmin, qmin = amplitudes(np.array([float(lo)]))
        praw, qraw = amplitudes(x)
        norm2 = np.dot(w, praw * praw + qraw * qraw)
        h += (
            pmin[0]
            * qmin[0]
            / (norm2 * exp(lo) / z * (2 * sqrt(1 - field.core**2) - 1))
        )
    ceiling = h_point(a)
    core_fraction = h / ceiling
    budget = dg / (2 - g_point(z))
    tv = np.dot(w, np.abs(density - p0 * p0 - q0 * q0)) / 2

    def loss(upper, lower):
        # Stable even when fidelity is within machine epsilon of one.
        dist2 = np.dot(w, (p - upper) ** 2 + (q - lower) ** 2)
        return dist2 * (1 - dist2 / 4)

    loss_z, loss_g = loss(p0, q0), loss(*reference(a, r, w))
    active = (x > lo + 1) & (x < log(35))
    velocity_defect = np.max(speed[active]) - z * sqrt(eta * (2 - z * z * eta))
    if positive:
        eps = 2e-9
        assert -eps < dg and u < 1 and energy <= u + eps
        assert 0 < core_fraction < 1 + eps
        assert tv <= 2 * budget + eps
        assert -eps < de <= b + eps and shift < eps
        assert loss_z <= state_bound + eps
        assert loss_z <= (19 - 11 * gamma) * budget / 6 + eps
        assert loss_g <= 8 / 3 * (1 - core_fraction) + eps
        assert velocity_defect < eps
        assert np.min(np.diff(speed[active])) > -eps
        signed = w * (density - p0 * p0 - q0 * q0)
        assert np.max(np.cumsum(signed)) < eps
        assert_close("crossing / total variation", -np.min(np.cumsum(signed)), tv, eps)
    sampled = None
    if radii is not None:
        # Expose only the normalized position density for a separate inverse test.
        big, little = amplitudes(np.log(z * radii))
        pp, qq = amplitudes(x)
        sampled = (big**2 + little**2) / np.dot(w, pp**2 + qq**2)
    return Outcome(
        energy,
        g,
        h,
        dg,
        ceiling,
        loss_g,
        loss_z,
        tv,
        budget,
        core_fraction,
        velocity_defect,
        z,
        de,
        shift,
        shift_direct,
        state_bound,
        sampled,
    )


def exact_diffuse(kstr):
    """Independent 42-digit integration of the analytic spinor (unscaled m)."""
    with mp.workdps(42):
        k = mp.mpf(kstr)
        m = (1 + k * k) / (2 * k)
        b = 1 + k * k

        def density(r, power):
            t = b * r * r + 2 * r + 1
            integral = (2 * k * k * mp.log(t) - 4 * k * mp.atan(k * r / (1 + r))) / b
            f2 = mp.exp(-2 * (r + integral))
            return r**power * f2

        sums = [
            mp.quad(lambda r, power=power: density(r, power), [0, 1, 4, mp.inf])
            for power in range(1, 6)
        ]
        n = b * sums[3] + 2 * sums[2] + sums[1]
        return (
            float((1 - k * k) / b),
            float(8 * m * k * (sums[4] + sums[3]) / (3 * n)),
            float(k * (sums[1] + sums[0]) / (m * m * n)),
        )


def light_prediction(Z, field, s):
    """Test the physical inputs and outputs of the Lean light-ion inequalities."""
    radius, cube, _ = field.radii
    if Z == 6:
        assert 2.46 <= radius <= 2.48 and cube < 2.68
        assert 9.9e-11 <= s.de <= 1.032e-10
        assert 3.95e-10 <= s.dg <= 4.128e-10
        assert -1.17e-13 < s.shift <= -3.67e-14
        assert s.tv < 6.46e-7
    if Z == 14:
        assert 3.11 <= radius <= 3.13 and cube < 3.32
        assert 4.65e-9 <= s.de <= 5.29e-9
        assert 1.85e-8 <= s.dg <= 2.116e-8
        assert -1.95e-11 < s.shift <= -5.05e-12
        assert s.tv < 6.07e-6
        # Cakir et al., arXiv:2006.14261 Table II, leading FNS row.
        assert_close("silicon reduced g", s.shift, -9.716e-12, 0.047e-12)


def benchmark(fine: bool):
    print(
        "Model        E/m          g direct        delta g        H           H/C(g)"
        "       1-F_g       TV_Z        2d_Z"
    )
    # The point ion is a zero-deficit control. The second one stresses
    # convergence very close to the dipole singularity gamma=1/2.
    for z in (0.6, 118 / INV_ALPHA):
        result = solve(shells("point", z, [(1.0, 0.0)]), fine)
        assert_close("point energy", result.energy, sqrt(1 - z * z), 3e-12)
        assert_close("point g", result.g, g_point(z), 4e-11)
        assert_close("point H", result.h / h_point(z), 1, 4e-9)
        assert result.tv < 3e-10 and result.loss_g < 1e-16
    print("Zero-deficit controls passed at z=0.6 and Z=118.")
    for k in ("0.2", "0.05"):
        model = diffuse(float(k))
        answer = solve(model, fine)
        answer.report(model.label)
        expected = exact_diffuse(k)
        for name, val, ref in zip(
            ("E/m", "g", "H"), (answer.energy, answer.g, answer.h), expected
        ):
            assert_close(f"diffuse {name}", val / ref, 1, 2e-10)
        assert answer.core_fraction < 0.52
    print("Independent analytic-wave quadrature passed.")
    readings = []
    residuals = []
    points = 6401 if fine else 3201
    for Z, radius, published in IONS:
        model = fermi(Z, radius, points)
        s = solve(model, fine)
        s.report(model.label)
        source_factor = (8 / 3) * s.z**4 * (radius / COMPTON) ** (2 * sqrt(1 - s.z**2))
        gn = s.dg / source_factor
        # Print the sensitivity to using the exact second moment instead.
        fitted = fermi(Z, radius, points, exact_rms=True)
        exact = solve(fitted, fine)
        gn_exact = exact.dg / source_factor
        residuals.append((Z, s, exact))
        readings.append((Z, gn, published, gn_exact, 1 - s.h / h_point(s.z)))
        assert_close(
            f"Tabulated G_N for Z={Z}", gn, published, 0.0005 if Z == 6 else 0.00005
        )
        if Z in (6, 14):
            light_prediction(Z, model, s)
            light_prediction(Z, fitted, exact)
        if Z == 83:
            # Shabaev et al., arXiv:physics/9706031, Table 3, with different
            # charge inputs. This is a scale check, not the same nucleus model.
            assert_close("Bi charge correction", 1 - s.h / h_point(s.z), 0.1111, 0.0004)
    for model in (
        sphere(0.6, 0.5),
        shells("thin shell", 0.8, [(1, 0.1)]),
        shells("point+shell", 0.8, [(0.5, 0), (0.5, 0.1)]),
    ):
        s = solve(model, fine)
        s.report(model.label)
    print("Matching nuclear size factors from arXiv:1310.0200, Table 1")
    print(" Z   G_N approx c   published    G_N rms fit   1-H/H_Z (approx c)")
    for Z, gn, pub, alt, delta in readings:
        print(f"{Z:2d}    {gn:.7f}     {pub:.4f}        {alt:.7f}      {delta:.8f}")

    print("Static energy, reduced g corrections (factorized / direct), exact-rms shift")
    print(
        " Z   delta E/m     reduced       direct       exact-rms    1-F_Z        bound"
    )
    for Z, s, alt in residuals:
        print(
            f"{Z:2d} {s.de:12.5e} {s.shift:12.5e} {s.shift_direct:12.5e} "
            f"{alt.shift:12.5e} {s.loss_z:12.5e} {s.state_bound:12.5e}"
        )
        assert s.shift_direct < 0 and alt.shift_direct < 0
        assert s.shift < 0 and alt.shift < 0

    # Signed model. A sharp negative screening shell lies outside the
    # positive point source. Violations here test the domain of the theorem.
    signed = shells("signed", 0.4, [(1.4, 0), (-0.4, 0.5)])
    out = solve(signed, fine, positive=False)
    print("Outside the hypotheses: signed shell at r=0.5")
    print(
        f"  g-g_Z = {out.dg:.7f}, H/C(g) = {out.core_fraction:.7f}, reduced = {out.shift:.7f}"
    )
    assert out.core_fraction > 1.3 and out.dg < -0.009 and out.shift > 0.0002


def compare_shells(z, charges, base, fine):
    """Check the extremizers and the scaling law at fixed charge."""
    second = sum(w * r * r for w, r in charges)
    third = sum(w * r**3 for w, r in charges)
    outer = max(r for _, r in charges)
    w = second / outer**2

    def sample(name, points):
        return solve(shells(name, z, points), fine)

    low = sample("two ends", [(1 - w, 0), (w, outer)])
    high = sample("thin shell", [(1, sqrt(second))])
    scale = 1.15
    larger = sample("expanded", [(w, scale * r) for w, r in charges])
    # The extremizers can coincide. Allow roundoff in degenerate cases.
    tol = 2e-10 * z**2
    for attr in ("de", "dg"):
        x = getattr(base, attr)
        assert getattr(low, attr) - tol <= x <= getattr(high, attr) + tol
        assert x <= getattr(larger, attr) + tol
    power = 2 * sqrt(1 - z * z)
    assert larger.de <= base.de * scale**power + tol
    # Secant slopes of the mass-dependent energy lie between the
    # derivatives, evaluated here as g shifts in the two size models.
    slope = (scale * larger.de - base.de) / (scale - 1)
    assert 0.75 * base.dg - tol <= slope <= 0.75 * larger.dg + tol
    if power >= 1.862 and base.de <= z**2 * 0.0000285:
        b = 0.75 * base.dg
        t = 0.5 * third / second
        k = 0.5 + 6.25 * base.de / (1 - power / 2) - base.de
        assert (0.5 + power / 2 - 0.00632 - 1.00005 * z * t) * base.de <= k * b + tol


def stress(count, fine):
    """Fixed seed, nonnegative shell mixtures with a broad range of radii."""
    rng = np.random.default_rng(87011)
    worst = np.zeros(3)
    for i in range(count):
        z = rng.uniform(0.025, 0.86)
        n = int(rng.integers(2, 8))
        radii = 10 ** rng.uniform(-4, 0.45, size=n) / z
        if i % 2 == 0:
            radii[0] = 0
        charges = list(zip(rng.dirichlet(np.ones(n)), radii))
        sol = solve(shells(f"mixture {i}", z, charges), fine)
        compare_shells(z, charges, sol, fine)
        if sol.budget > 1e-8:
            worst = np.maximum(
                worst,
                [
                    sol.tv / (2 * sol.budget),
                    3 * sol.loss_g / (8 * (1 - sol.core_fraction)),
                    sol.loss_z / sol.budget,
                ],
            )
    print(f"{count} mixtures passed, each with both extremizers and a dilation.")
    print("Largest observed ratios  TV_Z/(2d_Z), (1-F_g)/(8 delta/3), (1-F_Z)/d_Z:")
    print("  " + " ".join(f"{w:.6g}" for w in worst))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fine",
        action="store_true",
        help="tighten ODE, integration, endpoint and grid settings",
    )
    parser.add_argument(
        "--stress",
        type=int,
        default=0,
        help="also try this many reproducible positive shell mixtures",
    )
    args = parser.parse_args()
    benchmark(args.fine)
    if args.stress:
        stress(args.stress, args.fine)
