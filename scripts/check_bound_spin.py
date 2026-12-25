"""Independent shooting tests for the sharp Dirac spin-orbit bounds.

Python 3.10+, mpmath, NumPy and SciPy. Run from the repository root.
The shooting code takes no Coulomb eigenvalue or comparison formula as
input. It matches the unwrapped angle, so passing a node is detectable.
All checks are numerical. See paper/spinorbit.tex for the Lean results.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import pairwise
from math import asin, exp, log, pi, sin, sqrt

import numpy as np
from check_bound import Field, assert_close, shells, sphere
from mpmath import mp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, root


@dataclass(frozen=True)
class Bound:
    binding: float
    nodes: int


def shoot(field: Field, kappa: int, fine: bool = False, *, radial_nodes=0):
    """Return 1-E. Mass is one and x=log(q*r) with q=z/n.
    The inner limiting phase uses only the charge at the origin. At the
    outer end use the free decaying solution. Integrate independently
    to λ*r=n, with λ=sqrt(1-E²), and solve for eta=(1-E)/q^2. The integer
    radial_nodes fixes the branch by an unwrapped phase match, not a sign at one point.
    """
    assert kappa and 0 <= field.core < 1 and field.z > 0
    n = (abs(kappa) + int(kappa > 0)) + radial_nodes
    q = field.z / n
    inner_scale = field.z / max(field.core, field.z)
    left = (-42 if fine else -32) + log(inner_scale)
    cuts = sorted({log(q * r) for r in field.cuts if r > 0})
    init = asin(field.core / abs(kappa)) / 2 - (pi / 2 if kappa > 0 else 0)
    tol = 7e-14 if fine else 1e-12

    def propagate(eta, outward, check=False):
        def ode(x, phase):
            t = exp(x)
            a = q * phase[0]
            return (
                t * (2 * (sin(a) / q) ** 2 - eta)
                + n * field.profile(t / q)
                + kappa * sin(2 * a) / q,
            )

        decay = sqrt(eta * (2 - q * q * eta))
        meet = log(n / decay)
        right = log(max(85 if fine else 53, 7 * n) / decay)
        start = left if outward else right
        # Work in theta/q. Keep track of pi explicitly for excited waves.
        angle = init if outward else asin(q * sqrt(eta / 2)) + radial_nodes * pi
        state = (angle / q,)
        low, high = sorted([start, meet])
        steps = [
            start,
            *sorted((x for x in cuts if low < x < high), reverse=not outward),
            meet,
        ]
        track = []
        for a, b in pairwise(steps):
            result = solve_ivp(
                ode,
                (a, b),
                state,
                method="DOP853",
                rtol=tol,
                atol=tol / 30,
                max_step=0.20 if fine else 0.30,
            )
            if not result.success:
                raise ArithmeticError(result.message)
            state = result.y[:, -1]
            if check:
                track.extend(q * result.y[0])
        return state[0], track

    def mismatch(eta):
        return propagate(eta, True)[0] - propagate(eta, False)[0]

    # Bracket both long-range and tightly bound levels with different length scales.
    a, b = 0.12, min(0.79, 0.97 / q**2)
    while mismatch(a) < 0 and a > 1e-6:
        a /= 2
    while mismatch(b) > 0 and b < 0.995 / q**2:
        b = min(2.0 * b, 0.995 / q**2)
    eta = brentq(mismatch, a, b, xtol=6e-16, rtol=1e-15)
    l, u = propagate(eta, True, True)
    h, v = propagate(eta, False, True)
    assert_close("unwrapped match", l, h, 4e-9)
    phase = np.asarray(u + v[::-1])
    # A regular positive-kappa wave can start arbitrarily close to
    # -pi/2. Discard its numerically unresolved inner endpoint.
    live = np.flatnonzero(phase > -pi / 2 + 1e-8)[0]
    phase = phase[live:]
    nodes = int(np.count_nonzero(np.diff(np.signbit(np.cos(phase)))))
    if nodes != radial_nodes or min(phase) < -pi / 2 - 1e-7:
        raise ArithmeticError(f"{field.label=} {kappa=} {nodes=} {radial_nodes=}")
    return Bound(q * q * eta, nodes)


def coulomb(z, k, ctx=mp):
    """Lower and upper energies and the point gap without cancellation."""
    n = k + 1
    g = ctx.sqrt(k * k - z * z)
    U = ctx.sqrt(k * k + 1 + 2 * g)
    E, e = ctx.sqrt(1 - (z / n) ** 2), (1 + g) / U
    return e, E, 2 * z**4 / ((k + g) * n * n * U * U * (E + e))


def hydrogen():
    # Deterministic nominal inputs as in hydrogen_best_values. The
    # decimals reported below are arithmetic precision only.
    with mp.workdps(55):
        m = mp.mpf
        M = m("8.1871057880") / m("6.62607015") * 10**14
        x = m("1836.152673426")
        B = (m("109678.7717") - m("82258.9191")) * m("29979.2458")
        delta = m("10969.13")
        z = 1 / m("137.035999177")
        ref = M * coulomb(z, 1)[2]
        print(
            "nominal H inputs (MHz), lower binding", mp.nstr(B, 17), "interval", delta
        )
        print("point at alpha and electron mass", mp.nstr(ref, 16))
        assert m("10949.647") < ref < m("10949.649")
        for scale, lo, hi in [
            (M, "15.699427", "15.699428"),
            (M * x / (x + 1), "12.720951", "12.720952"),
        ]:

            def residual(charge, scale=scale):
                e, E, _ = coulomb(charge, 1)
                return (B - scale * (1 - e), scale * (1 - E) - (B - delta))

            charge = mp.findroot(
                lambda q: residual(q)[0] - residual(q)[1], (z / 2, z * 2)
            )
            a, b = residual(charge)
            assert abs(a - b) < m("1e-36") and m(lo) < a < m(hi)
            # Move off the optimizer in both directions.
            for step in [m("-1e-10"), m("1e-10")]:
                assert max(map(abs, residual(charge + step))) > a
            print(
                "M",
                mp.nstr(scale, 16),
                "best charge",
                mp.nstr(charge, 15),
                "minimum max error (MHz)",
                mp.nstr(a, 14),
            )


def doublet(field, k, fine=False, *, signed=False, report=True):
    n = k + 1
    a = shoot(field, k, fine).binding
    b = shoot(field, -n, fine).binding
    q = n * sqrt(b * (2 - b))
    point = float(coulomb(mp.mpf(field.z), k)[2])
    limit = float(coulomb(mp.mpf(q), k)[2])
    delta = a - b
    if report:
        print(
            f"{field.label:17} {k:2d} {field.z:.4f} {q:.9f} {delta:14.7g} "
            f"{delta / point:12.7f} {delta / limit:12.7f}"
        )
    if not signed:
        assert 0 < delta <= limit * (1 + 1e-6) and q <= field.z * (1 + 2e-9)
        assert delta <= point * (1 + 1e-6)
        if k == 1:
            assert delta < 2 * a * a * (1 + 1e-7)
            assert delta * (2 - a - b) <= (a * (2 - a)) ** 2 * (1 + 1e-7)
    return a, b, delta / point, delta / limit


def mixed_test(k, z, fine):
    """Tune the three inverse-radius tents of local_doublet.

    Integrate only the phase deviations from the analytic point pair
    across the disturbed annulus. Then solve for both energies again
    on the entire ray, with no prescribed point spectrum.
    """
    m, d, eta = 0.65, 0.17, 0.8 * min(z, 1 - z)
    n = k + 1
    q = z / n
    radii = np.arange(7) * d + (m - d)

    def bumps(s):
        return np.maximum(d - np.abs(s - radii[1::2]), 0.0)

    # v = -z/r + q * eta * mixture in u=1/(qr)
    def mix(s, f):
        a, b = f
        return eta * np.dot(bumps(s), [a * b, -(1 - a), a * (1 - b)])

    g = sqrt(k * k - z * z)
    U = sqrt(k * k + 1 + 2 * g)
    c = U * (U + k) / (U + n)
    b = z * c / (g + k)
    sl = z / (U + g + 1)
    _, E, _ = map(float, coulomb(z, k))

    def ref(x):
        r = x / q
        return np.arctan([(sl * r - c) / (r + b), q / (1 + E)])

    inds = np.array([k, -n])

    def res(f):
        def deriv(x, a):
            t = ref(x)
            return -mix(1 / x, f) + 2 * np.sin(a) * (
                np.sin(2 * t + a) / q + inds * np.cos(2 * t + a) / x
            )

        path = 1 / radii[::-1]
        a = (0.0, 0.0)
        for r1, r2 in pairwise(path):
            a = solve_ivp(
                deriv, (r1, r2), a, method="DOP853", atol=1e-14, rtol=1e-12
            ).y[:, -1]
        return a

    assert np.linalg.norm(res((0.5, 0.5))) > 1e-11
    sol = root(res, (0.59, 0.6), tol=1e-10)
    assert sol.success and np.all((sol.x > 0) & (sol.x < 1))
    assert np.linalg.norm(res(sol.x)) < 5e-13
    f = sol.x
    field = Field(
        "tents",
        z,
        z,
        lambda r: 1 - r * q * mix(1 / (r * q), f) / z,
        tuple(1 / (q * radii[::-1])),
    )
    print(f"mixed tents z={z:.8f} k={k} t={f[0]:.10f} x={f[1]:.10f}")
    for j in [k, -n, -1, -(n + 1)]:
        a = shoot(field, j, fine).binding
        b = shoot(shells("pt", z, [(1, 0)]), j, fine).binding
        rel = (a - b) / b
        print(f"  kappa={j:3d}  fractional binding change {rel:.5g}")
        if j in (k, -n):
            assert abs(rel) < 1e-9
        else:
            assert abs(rel) > 1e-8


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fine", action="store_true", help="longer domain, tighter ODE tolerance"
    )
    parser.add_argument(
        "--stress", type=int, default=0, help="random atomic and shell mixtures"
    )
    args = parser.parse_args()
    hydrogen()
    print(
        "source             k z      matched q     gap            /fixed-z    /matched"
    )
    for k, z in [(1, 0.00729735), (1, 0.9), (1, 0.999), (2, 0.4), (4, 0.8)]:
        field = shells("point", z, [(1.0, 0.0)])
        a, b, x, y = doublet(field, k, args.fine)
        e, E, _ = coulomb(mp.mpf(z), k)
        assert_close("point upper", 1 - b, float(E), 1e-11)
        assert_close("point lower", 1 - a, float(e), 1e-11)
        assert_close("gap ratio", x, 1, 1e-6)
        assert_close("matched ratio", y, 1, 1e-6)
    for k in (1, 2, 4):
        for field in (
            shells("shell", 0.7, [(1.0, 6.0)]),
            sphere(0.8, 12.0),
            shells(
                "point + shells",
                0.9,
                [(0.14, 0.0), (0.41, 0.21), (0.25, 3.9), (0.2, 57.0)],
            ),
            shells("wide shell", 0.9, [(1.0, 30.0)]),
        ):
            a, b, x, y = doublet(field, k, args.fine)
            assert 0 < x < y < 1
    # Point plus a strictly smaller opposing cloud. The inequality reverses
    # at both fixed exterior charge and matched upper energy.
    for k in (1, 2, 3):
        for z, core, R in [(0.6, 0.72, 4.0), (0.3, 0.9, 10.0), (0.1, 0.95, 17.0)]:
            f = shells("screened", z, [(core / z, 0.0), (1 - core / z, R)])
            a, b, x, y = doublet(f, k, args.fine, signed=True)
            assert x > y > 1
            assert a - b < float(coulomb(mp.mpf(core), k)[2]) * (1 + 1e-8)
    for z, k in [(0.65, 1), (0.9, 1), (0.4, 2), (0.8, 3), (0.00729735257, 1)]:
        mixed_test(k, z, args.fine)
    rng = np.random.default_rng(92323)
    stats = []
    for _ in range(args.stress):
        k = int(rng.integers(1, 6))
        z = rng.uniform(0.11, 0.999)
        weights = rng.dirichlet(np.ones(4))
        radii = np.r_[0, np.exp(rng.uniform(-3, 3.3, 3))]
        field = shells("mixture", z, list(zip(weights, radii)))
        *_, ratio = doublet(field, k, args.fine, report=False)
        stats.append(ratio)
    if stats:
        print(
            "stress tests",
            len(stats),
            "range relative to matched limit",
            min(stats),
            max(stats),
        )


if __name__ == "__main__":
    main()
