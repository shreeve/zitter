"""Numerical cross-checks of paper/moment.tex. Run with Python 3, NumPy and mpmath.

The calculations include noncollinear momenta, quadrature in two different
parameterizations, and an independent dilogarithm formula (Passera, Eq. 4,
https://arxiv.org/pdf/hep-ph/0606174#page=2). These checks are not used by Lean.
The comparison data and the precise scope of each input are given in the paper.
"""

from math import sqrt
from pathlib import Path
import re

import numpy as np
from mpmath import mp

INV_ALPHA = "137.035999206"  # 2020 rubidium recoil
MOMENTS = ("0.0007176", "0.00011644", "0.00003041")  # KNT, 2018 table
MOMENT_ERRORS = ("0.0000026", "0.00000063", "0.00000029")
LEPTONS = (("electron", "1"), ("muon", "0.00483633170"), ("tau", "0.000287585"))


def dirac_matrices():
    pauli = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
    return np.stack([np.kron(pauli[2], np.eye(2)),
                     *(np.kron(1j * pauli[1], sigma) for sigma in pauli)])


def matrix_check():
    """Evaluate the original triangle. Project by least squares, without a trace formula."""
    g = dirac_matrices()
    unit = np.eye(4)
    metric = np.array([1, -1, -1, -1])
    rng = np.random.default_rng(117)
    checks = 0

    def slash(q):
        return np.einsum("a,aij->ij", q * metric, g)

    for mass in (0.3, 1.0, 2.15):
        def free():
            u = rng.normal(size=3)
            return np.r_[sqrt(mass**2 + u @ u), u]

        for _ in range(6):
            p, k = free(), free()
            q, s = k - p, k + p
            left, right = slash(k) + mass*unit, slash(p) + mass*unit
            anti = slash(p) - mass*unit
            pair = -sum(e*np.trace(left @ a @ anti @ a) for e, a in zip(metric, g))
            np.testing.assert_allclose(pair, 4*((s*metric) @ s + 2*mass**2), atol=2e-12)
            np.testing.assert_allclose(left @ slash(s) @ anti, 0, atol=3e-13)
            mag = (slash(q) @ g - g @ slash(q))/(4*mass)
            basis = np.stack([(left @ a @ right).ravel() for a in (g, mag)], axis=1)
            r, v, u = rng.uniform(0.04, 0.96, 3)
            x, y = r*v, r*(1-v)

            def triangle(ell):
                b = (slash(k-ell) + mass*unit) @ g @ (slash(p-ell) + mass*unit)
                return sum(e*(a @ b @ a) for e, a in zip(metric, g))

            # The eight signed Euclidean axes have the correct spherical
            # second moments. The time coordinate is Wick rotated.
            steps = np.diag([1j, 1, 1, 1]) * sqrt(u)
            samples = [triangle(center + sign*step) for step in steps for sign in (1, -1)
                       for center in (x*p+y*k, y*p+x*k)]
            vertex = left @ np.mean(samples, axis=0) @ right
            fit, _, rank, _ = np.linalg.lstsq(basis, vertex.ravel(), rcond=None)
            assert rank == 2
            np.testing.assert_allclose(basis @ fit, vertex.ravel(), atol=3e-11)
            np.testing.assert_allclose(fit[1], -4*mass**2*r*(1-r), rtol=1e-10, atol=2e-12)
            # A nonzero longitudinal numerator has no magnetic coefficient.
            ell = rng.normal(size=4)
            longitudinal = (left @ slash(ell) @ (slash(k-ell)+mass*unit) @ g
                            @ (slash(p-ell)+mass*unit) @ slash(ell) @ right)
            pure = np.linalg.lstsq(basis, longitudinal.ravel(), rcond=None)[0]
            np.testing.assert_allclose(pure[1], 0, atol=2e-10)
            checks += 1
    print(f"Matrix checks: {checks} noncollinear pairs, 3 external masses")


def spin_check():
    """Use explicit normalized spinors. Test all matrix units and random complex inputs."""
    g = dirac_matrices()
    g[1:] *= -1  # Raised spatial matrices in the repository's convention
    metric = np.array([1, -1, -1, -1])
    sx = np.array([[0, 1], [1, 0]])
    y = np.array([[1, 1j], [1, -1j]]) / sqrt(2)
    rng = np.random.default_rng(139)
    checks = 0
    for m in (0.3, 1., 2.15):
        for b in (0.19, -0.19, 0.83, -0.83):
            e = sqrt(m*m + b*b)
            t, s = -4*b*b, 4*e*e
            k, p = e*g[0] - b*g[1], e*g[0] + b*g[1]
            left, right = k + m*np.eye(4), p + m*np.eye(4)
            out = np.vstack([np.eye(2), -b*sx/(e+m)]) * sqrt(e+m)
            inc = np.vstack([np.eye(2), b*sx/(e+m)]) * sqrt(e+m)
            adj = out.conj().T @ g[0]
            np.testing.assert_allclose(out @ adj, left, atol=2e-15)
            np.testing.assert_allclose(adj @ out, 2*m*np.eye(2), atol=2e-15)
            np.testing.assert_allclose(p @ inc, m*inc, atol=2e-15)
            mag = ((k-p) @ g - g @ (k-p))/(4*m)
            f, h = 0.41-0.73j, -0.33+0.22j
            def triangle(ell):
                shift = np.einsum("a,aij->ij", ell * metric, g)
                u = (left-shift) @ g @ (right-shift)
                return sum(sign*(a @ u @ a) for sign, a in zip(metric, g))

            ell = np.vstack([[0, 0, 1, 0], rng.normal(size=(5, 4))])
            samples = np.stack([triangle(v) for v in np.vstack([ell, ell[:, [0, 1, 3, 2]]])])
            data = np.concatenate([(f*g+h*mag)[None], np.eye(64).reshape(64, 4, 4, 4),
                                   rng.normal(size=(8, 4, 4, 4, 2)) @ np.array([1, 1j]), samples])
            j = adj @ data @ inc
            ge = np.trace(j[:, 0], axis1=1, axis2=2)/(4*m)
            gz = -1j*(j[:, 2, 0, 0]-j[:, 2, 1, 1])/(4*b)
            jy = y.conj() @ j[:, 3] @ y.T
            gy = 1j*(jy[:, 0, 0]-jy[:, 1, 1])/(4*b)
            np.testing.assert_allclose([ge[0], gz[0], gy[0]],
                                       [f-b*b/m**2*h, f+h, f+h], atol=2e-14)
            # The true numerator can fail a two-form-factor fit before integration.
            n = len(ell)
            basis = np.stack([(adj @ a @ inc).ravel() for a in (g, mag)], axis=1)
            target = j[-2*n].ravel()
            fit = np.linalg.lstsq(basis, target, rcond=None)[0]
            assert np.linalg.norm(target-basis @ fit) > 1e-3
            residual = (gz-gy)[-2*n:]
            np.testing.assert_allclose(residual[:n], 4*(ell[:, 2]**2-ell[:, 3]**2), atol=1e-12)
            np.testing.assert_allclose(residual[:n]+residual[n:], 0, atol=1e-12)
            spin = (m/e)**2*((gz+gy)/2-ge)
            full = left @ data @ right
            a = np.trace(g @ full, axis1=2, axis2=3) @ metric
            d = 2*e*np.trace(full[:, 0], axis1=1, axis2=2)
            trace = -m*((2*m*m+t)*d-m*s*a)/(t*s*s)
            np.testing.assert_allclose(spin, trace, rtol=5e-12, atol=5e-13)
            checks += len(data)
    print(f"Breit spinors: {checks} charge and spin tests, both momentum directions")


def contour_check():
    """Compare the uncombined real-energy integral and the rotated parameter square."""
    g = dirac_matrices()
    metric = np.array([1, -1, -1, -1])
    unit = np.eye(4)
    p3, k3 = np.array([0.1, 0.4, -0.2]), np.array([0.5, -0.3, 0.3])
    ell = np.array([0.33, -0.08, -0.24])
    m = 0.89
    p = np.r_[sqrt(m*m + p3 @ p3), p3]
    k = np.r_[sqrt(m*m + k3 @ k3), k3]
    t = ((k-p)*metric) @ (k-p)
    s = 4*m*m - t

    def slash(v):
        return np.einsum("a,aij->ij", v * metric, g)

    def project(energy):
        u = np.r_[energy, ell]
        y = (slash(k-u) + m*unit) @ g @ (slash(p-u) + m*unit)
        x = (slash(k) + m*unit) @ sum(e*(a @ y @ a) for e, a in zip(metric, g)) @ (
            slash(p) + m*unit)
        a = metric @ np.trace(g @ x, axis1=1, axis2=2)
        b = ((p+k)*metric) @ np.trace(x, axis1=1, axis2=2)
        return -4*m*((2*m*m + t)*b - m*s*a) / (4*t*s*s)

    p0 = project(0)
    p1 = (project(1) - project(-1))/2
    p2 = (project(1) + project(-1))/2 - p0
    np.testing.assert_allclose(project(0.2+1.3j), p0 + (0.2+1.3j)*(p1+(0.2+1.3j)*p2))
    nodes, weights = np.polynomial.legendre.leggauss(75)
    r = (nodes+1)/2
    w = weights/2
    x = r[:, None]*r
    y = r[:, None]*(1-r)
    shift = x*p[0] + y*k[0]
    base = np.sum((ell-x[..., None]*p3-y[..., None]*k3)**2, axis=2)
    base += (x+y)**2*m*m - x*y*t
    a, b = mp.mpf(m*m+(p3-ell) @ (p3-ell)), mp.mpf(m*m+(k3-ell) @ (k3-ell))
    m0, m1, m2 = map(mp.mpc, (p0, p1, p2))
    for epsilon in (0.65, 0.28):
        def original(e):
            d = e*e - mp.mpf(ell @ ell) + epsilon*1j
            return ((m0 + e*(m1 + e*m2)) * (1/(d-0.45) - 1/(d-7.0))
                    / (((e-p[0])**2-a+epsilon*1j)*((e-k[0])**2-b+epsilon*1j)))

        def rotated(u):
            # Integrate the translated quadratic analytically over Euclidean time.
            d = base+(1-x-y)*u - epsilon*1j
            z = np.pi/8*(3*(p0+shift*(p1+shift*p2))/d**2.5 - p2/d**1.5)
            return -1j * ((2*w*r) @ z @ w)

        with mp.workdps(38):
            lhs = mp.quad(original, [-mp.inf, -3, -1, 0, 1, 2, 2.5, 3, mp.inf])
        rhs = rotated(0.45) - rotated(7.0)
        np.testing.assert_allclose(complex(lhs), rhs, rtol=2e-11, atol=2e-12)
        assert abs(rhs) > 1e-3
    print("Wick rotation: both real-energy integrals agree with the parameter calculation.")

    # A second test inserts the charge-subtracted photon function before
    # integrating real energy. Compare against integrating the pair density
    # against the rotated triangles. Omit the same overall alpha/(3*pi)
    # in both. The log is evaluated on the causal side of the cut.
    def continued(z, mass):
        h = mass*mass/z
        s = np.sqrt(1-4*h)
        log = np.log(-(1+s)**2/(4*h))
        return (-5/3 - 4*h + (1+2*h)*s*log)/z

    def test_fold(order, mass, epsilon, V):
        nodes, weights = np.polynomial.legendre.leggauss(order)
        # Use a separate quadrature on the whole real-energy axis. With
        # E=tan(theta), the two endpoints correspond to infinite energies.
        # Resolve both pair thresholds instead of relying on a regular
        # energy grid to sample the narrow feature above threshold.
        pair = np.sqrt(ell @ ell + 4*mass*mass + np.array([0.0, V]))
        edges = np.arctan(np.unique(np.r_[-np.inf, -pair, -5, -3, -2, -1, 0, 1, 2, 3, 5,
                                         pair, np.inf]))
        mid = (edges[1:]+edges[:-1])/2
        steps = np.diff(edges)/2
        e = np.tan(mid[:, None] + steps[:, None]*nodes)
        z = e*e - ell @ ell + epsilon*1j
        den = ((e-p[0])**2-float(a)+epsilon*1j)*((e-k[0])**2-float(b)+epsilon*1j)
        integrand = (p0 + e*(p1 + e*p2)) * (continued(z, mass) - continued(z-V, mass))
        direct = steps @ ((integrand*(1+e*e)/den) @ weights)

        # Adaptive spacing near r=1 for heavy spectral states.
        u, wt = (nodes+1)/2, weights/2
        rr = 1-u**3
        xx, yy = rr[:, None]*u, rr[:, None]*(1-u)
        center = xx*p[0] + yy*k[0]
        base = np.sum((ell-xx[..., None]*p3-yy[..., None]*k3)**2, axis=2)
        base = base+rr[:, None]**2*m*m-xx*yy*t-epsilon*1j
        num = 3*(p0+center*(p1+center*p2))
        left = 6*rr*u**2*wt
        folded = 0j
        for y, dy in zip(u, wt):
            v = 1-y*y
            den = y*y*(2-y*y)
            mass2 = 4*mass*mass/den
            low = base+u[:, None]**3*mass2
            high = low+u[:, None]**3*V
            diff = num*(low**-2.5-high**-2.5)-p2*(low**-1.5-high**-1.5)
            folded += 2*y*dy*v*v*(3-v*v)/den * (left @ diff @ wt)
        return direct, -1j*np.pi/8*folded

    for mass, eps, V in ((0.45, 0.63, 2.5), (1.4, 0.31, 4.1)):
        for re in (-3.0, 0, 4*mass*mass, 9*mass*mass):
            z = mp.mpc(re, eps)
            edge = mp.mpf('0.25')
            if re > 4*mass*mass:
                edge = (1-mp.sqrt(1-4*mass**2/re))/2
            log = mp.quad(lambda v: 6*v*(1-v)*mp.log(1-z*v*(1-v)/mass**2),
                          [0, edge, 0.5, 1-edge, 1])/z
            np.testing.assert_allclose(continued(complex(z), mass), complex(log),
                                       rtol=2e-11, atol=1e-12)
        direct, folded = test_fold(96, mass, eps, V)
        check = test_fold(64, mass, eps, V)
        np.testing.assert_allclose(direct, folded, rtol=2e-10, atol=1e-11)
        np.testing.assert_allclose(check, [direct, folded], rtol=2e-10, atol=1e-11)
        assert abs(direct) > 1e-4
    print("Nested insertion: the continued complex logarithm and spectral fold agree.")


def bubble_check():
    """Direct 4x4 traces for all tensor entries, including the cutoff surface term."""
    g = dirac_matrices()
    axes = np.concatenate([1j*g[:1], -g[1:]])
    q, v = np.array([0.7, -0.23, 0.36, 0.65]), 0.39
    h = v*(1-v)
    eye = np.eye(4)
    proj = (q @ q)*eye - np.outer(q, q)
    R = 5.0
    u, w = np.polynomial.legendre.leggauss(60)
    radii = R*(u+1)/2
    grid = radii[:, None, None]*np.vstack([eye, -eye])[None, :, :]
    x = grid+v*q
    y = x-q

    def numerator(p, d):
        return sqrt(d)*eye + np.einsum("...i,ijk->...jk", p, axes)

    for d in (0.91, 2.71, 4.51):
        D = d + h*(q @ q)
        first = axes @ numerator(x, d)[:, :, None, :, :]
        second = axes @ numerator(y, d)[:, :, None, :, :]
        samples = -np.einsum("...aij,...bji->...ab", first, second)
        avg = samples.mean(axis=1)
        weights = np.pi**2*R*w*radii**3/(radii**2+D)**2
        integral = np.einsum("r,rij->ij", weights, avg)
        log = np.pi**2*(np.log1p(R*R/D)-R*R/(R*R+D))
        analytic = 2*np.pi**2*R**4/(R*R+D)*eye - 8*h*log*proj
        np.testing.assert_allclose(integral, analytic, rtol=3e-12, atol=1e-11)
    print("Bubble: all 16 entries agree for the three masses at finite cutoff.")


def passera(r):
    """Independent closed form. Large canceling terms require high precision."""
    if r == 1:
        return mp.mpf(119)/36 - mp.pi**2/3
    x = 1/r
    ell = mp.log(x)
    a = mp.pi**2/2 - ell*mp.log((1-x)/(1+x)) - mp.polylog(2, x) + mp.polylog(2, -x)
    b = mp.pi**2/3 - 2*ell*mp.log(1/x-x) - mp.polylog(2, x*x)
    result = -mp.mpf(25)/36 - ell/3 + x*x*(4+3*ell) + x/2*(1-5*x*x)*a + x**4*b
    assert abs(result.imag) < mp.mpf("1e-43")
    return result.real


def quadrature(ratio, n=320):
    """Under r = 1-u³ the log at r=1 becomes integrable with weight 3u⁵."""
    x, w = np.polynomial.legendre.leggauss(n)
    u = (x + 1)/2
    w = w/2
    v = u[:, None]
    d = float(ratio)**2
    k = d*(1-u**3)**2/u**3
    log = 6*v*(1-v)*np.log1p(k*v*(1-v))
    # The spectral response is concentrated near unit speed when k is large.
    z = 1-v**2
    pair = 2*v*z**2*(3-z**2)*k/(4+k*v**2*(2-v**2))
    return [(w @ f) @ (w*u**5) for f in (log, pair)]


def lepton_check():
    alpha = 1/mp.mpf(INV_ALPHA)
    print(f"One loop: {mp.nstr(alpha/(2*mp.pi), 18)}")
    print("Two-loop vacuum polarization")
    for name, value in LEPTONS:
        r = mp.mpf(value)
        a = passera(r)
        q = quadrature(r)
        np.testing.assert_allclose(q, float(a), rtol=2e-11, atol=0)
        shift = a*(alpha/mp.pi)**2*10**12
        print(f"  {name:8s}  coefficient {mp.nstr(a, 16):23s}  "
              f"shift {mp.nstr(shift, 14)} x 10^-12")
        if name == "muon":
            assert mp.mpf("2.80424483") <= shift <= mp.mpf("2.80424511")
        if name == "tau":
            assert mp.mpf("0.0099149") <= shift <= mp.mpf("0.0099177")
    for r in [mp.mpf(s) for s in ("0.00483633159", "0.00483633170", "0.00483633181",
                                    "0.000287566", "0.000287585", "0.000287604", "0.5")]:
        d = r*r
        a = passera(r)
        est = d/45 + d*d*(mp.log(d)/140 + mp.mpf(9)/19600)
        assert 0 <= est-a <= d**3*(2-mp.log(d))/125
    print("  Quadrature, closed form and heavy-mass bounds agree.")


def probe_check():
    """Find the actual minimum, then independently reproduce Lean's polynomial."""
    c = mp.mpf(2)/3

    def ratio(z):
        return mp.quad(lambda r: 2*r*r*(1-r)/((1-z)*r*r+z*c*(1-r)), [0, 1])

    def slope(z):
        return mp.quad(lambda r: 2*r*r*(1-r)*(r*r-c*(1-r))
                       / ((1-z)*r*r+z*c*(1-r))**2, [0, 1])

    z = mp.findroot(slope, (mp.mpf(".4"), mp.mpf(".5")))
    value = ratio(z)
    assert mp.mpf("0.5096691413") < value < mp.mpf("0.5096691414")
    print(f"Optimal probe: ratio {mp.nstr(value, 16)}, "
          f"mass M/m ~ {mp.nstr(mp.sqrt(c*z/(1-z)), 12)}")
    print(f"  Electron momentum: {mp.nstr(mp.sqrt(c)*mp.mpf('510.99895069'), 12)} keV/c")

    # Fit 1/D by degree 8 in L²(weight * D). Equalize the endpoint lower bounds.
    def moment(j):
        return mp.mpf(2)/((j+3)*(j+4))

    def gram(f):
        return mp.matrix([[f(i+j) for j in range(9)] for i in range(9)])

    light = gram(lambda j: moment(j+2))
    heavy = gram(lambda j: c*(moment(j)-moment(j+1)))
    b = mp.matrix([moment(j) for j in range(9)])

    def trial(u):
        return mp.lu_solve((1-u)*light + u*heavy, b)

    def diff(u):
        p = trial(u)
        return (p.T*(light-heavy)*p)[0]

    u = mp.findroot(diff, (mp.mpf(".4"), mp.mpf(".5")))
    coefficients = [int(mp.nint(x*10**13)) for x in trial(u)]
    file = Path(__file__).resolve().parents[1] / "Zitter" / "VectorCertificate.lean"
    data = file.read_text().split("def trial : Coeff :=", 1)[1].split("]", 1)[0]
    assert coefficients == list(map(int, re.findall(r"-?\d+", data)))
    print("  Reproduced all nine coefficients of the rational certificate.")


def hvp_check():
    """Compare two extremal integrals with the external HVP inputs held fixed."""
    b = (mp.mpf("0.51099895069")/(2*mp.mpf("139.57039")))**2
    scale = 10**12*b/(3*mp.pi*mp.mpf(INV_ALPHA))
    m0, m1, m2 = map(mp.mpf, MOMENTS)
    e0, e1, e2 = map(mp.mpf, MOMENT_ERRORS)
    a, c = b*m1/m0, b*m2/m1

    def weight(y):
        # Keep the unsimplified normalized kernel, resolving its endpoint layer.
        return mp.quad(lambda r: 3*r*r*(1-r)/(1-r+y*r*r), [0, 1-y, 1])

    low, high = weight(a), 1-a/c*(1-weight(c))
    assert (high-low)/low < mp.mpf("0.00000086")
    print("Leading electron HVP in 10^-12, holding three 2018 moments fixed")
    print(f"  Limiting values: {mp.nstr(scale*m0*low, 16)} to {mp.nstr(scale*m0*high, 16)}")
    print(f"  Relative spread: {mp.nstr(10**6*(high-low)/low, 9)} ppm")
    assert mp.mpf("1.8619212") < scale*m0*low < scale*m0*high < mp.mpf("1.8619229")

    # Two finite, positive spectral masses can interpolate between the extremes.
    for frac in ("0.00001", "0.5", "0.99999"):
        x = mp.mpf(frac)*a
        z = a+a*(c-a)/(a-x)
        p = (a-x)/(z-x)
        assert mp.almosteq((1-p)*x+p*z, a)
        assert mp.almosteq((1-p)*x*x+p*z*z, a*c)
        assert low < (1-p)*weight(x)+p*weight(z) < high

    # Independent one-error box, with no probability interpretation.
    assert mp.mpf("0.000000538") < b*(m1-e1)/(m0+e0)
    assert b*(m1+e1)/(m0-e0) < mp.mpf("0.000000549")
    assert mp.mpf("0.000000862") < b*(m2-e2)/(m1+e1)
    assert b*(m2+e2)/(m1-e1) < mp.mpf("0.00000089")
    lo = scale*(m0-e0-mp.mpf("37.071")*b*(m1+e1))
    hi = scale*(m0+e0-mp.mpf("35.51")*b*(m1-e1))
    assert mp.mpf("1.85517") <= lo < hi <= mp.mpf("1.86867")
    print(f"  Input box enclosure before rounding: {mp.nstr(lo, 12)} to {mp.nstr(hi, 12)}")

    # For the comparison only, impose 0 < x <= 1 in both problems.
    # Bell and de Rafael, evaluated with the same masses and coupling.
    one_lo, one_hi = scale*(m0-e0)*weight(b), scale*(m0+e0)
    width = one_hi-one_lo
    assert one_lo < lo and hi < one_hi
    assert mp.mpf("0.013688") < width < mp.mpf("0.013690")

    # Solve the two-atom equations without using the weights from Lean.
    x = mp.mpf("0.1")
    z = (m2-x*m1)/(m1-x*m0)
    u, v = (m0*z-m1)/(x*(z-x)), (m1-m0*x)/(z*(z-x))
    assert 0 < x < z < 1 and min(u, v) > 0
    central = scale*(u*x*weight(b*x)+v*z*weight(b*z))
    assert scale*m0*low < central < scale*m0*high
    for j, (m, err) in enumerate(((m0, e0), (m1, e1), (m2, e2)), 1):
        moment = u*x**j+v*z**j
        assert mp.almosteq(moment, m)
        for sign in (-1, 1):
            f = 1+sign*e0/m0
            change = abs(f*moment-m)
            assert change <= err or mp.almosteq(change, err)
            assert lo <= f*central <= hi
    floor = 2*(e0/m0)*central
    assert mp.mpf("0.01349218") < floor < hi-lo < mp.mpf("0.0135")
    gain_lo, gain_hi = 1-(hi-lo)/width, 1-floor/width
    assert mp.mpf("0.0137") < gain_lo < gain_hi < mp.mpf("0.0145")
    assert width-floor < mp.mpf("0.00153")*mp.mpf("0.13")
    print(f"  One interval at threshold: {mp.nstr(one_lo, 13)} to {mp.nstr(one_hi, 13)}")
    print(f"  Width from rescaling alone: {mp.nstr(floor, 11)}")
    print(f"  Width reduction bracket (%): {mp.nstr(100*gain_lo, 8)} to {mp.nstr(100*gain_hi, 8)}")


if __name__ == "__main__":
    mp.dps = 80
    matrix_check()
    spin_check()
    contour_check()
    bubble_check()
    lepton_check()
    probe_check()
    hvp_check()
