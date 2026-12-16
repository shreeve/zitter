"""Recover ℏ/(2 mₑ c) from two positronium intervals, then predict a decay rate.

No input mass, Rydberg constant or tabulated α enters the inversion. The
published line estimates have apparatus and modeling corrections of their
own. This is neither a raw-data reanalysis nor a theoretical mass prediction.

Sources in order of use
  https://arxiv.org/pdf/2407.02443                triplet 1S–2S, abstract
  https://doi.org/10.1093/ptep/ptu181             direct hyperfine line
  https://arxiv.org/pdf/hep-ph/9901394#page=19   Eqs. (91)–(93)
  https://arxiv.org/pdf/hep-ph/0105034#page=2    decay expansion on p. 2
  https://arxiv.org/abs/0809.1594                intrinsic triplet rate
  https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=46
"""
from math import hypot, isclose, log, pi, sqrt
from typing import NamedTuple

# Ordinary frequencies (Hz). No Zeeman conversion using the Bohr magneton.
OPTICAL = 1_233_607_210.5e6
OPTICAL_ERROR = 49.6e6
HYPERFINE = 203.39e9
HYPERFINE_LO = hypot(0.14, 0.11) * 1e9
HYPERFINE_HI = hypot(0.15, 0.11) * 1e9
C = 299_792_458  # exact m/s
ZETA3 = 1.2020569031595942854  # sum 1/n³


def coefficients(a, order):
    """Multipliers of F=mₑc²/h through relative order 1, α or α².

    Optical and hyperfine values are frequencies. Decay is an inverse
    lifetime, so a factor 2π accompanies F in the decay expression.
    """
    if order not in (0, 1, 2) or not 0 < a <= 0.1:
        raise ValueError("Require order 0, 1 or 2 and 0 < α ≤ 0.1")
    u = 3 / 16
    v = 7 / 12
    w = 1.0
    if order >= 1:
        v -= (8 / 9 + log(2) / 2) * a / pi
        w -= 10.286606 * a / pi
    if order == 2:
        # Triplet shift = spin average + 1/4 of the hyperfine shift.
        # At n=2 minus n=1 the coefficient of a^4 is -719/3072.
        u -= (719 / 3072) * a**2
        v += a**2 * (
            -5 / 24 * log(a) + 1367 / (648 * pi**2) - 4297 / 3456
            + (221 / 144 + 1 / (2 * pi**2)) * log(2)
            - 53 * ZETA3 / (32 * pi**2) + 5 / 8 - 85 / 96
        )
        # B_o for the three-photon channel plus the five-photon contribution.
        w += (44.52 + 0.19) * (a / pi)**2 + a**2 * log(a) / 3
    return u * a**2, v * a**4, 4 * (pi**2 - 9) / 9 * a**6 * w


class Reading(NamedTuple):
    alpha: float
    frequency: float
    radius_fm: float
    decay: float


def read(f, g, order):
    """Solve the ratio first. The absolute unit enters only via f."""
    if min(f, g) <= 0:
        raise ValueError("Positive interval measurements required")

    def ratio(a):
        optical, hyperfine, _ = coefficients(a, order)
        return hyperfine / optical

    lo, hi = 0.0, 0.1
    if g / f > ratio(hi):
        raise ValueError("Ratio outside the weak-coupling search range")
    for _ in range(90):
        mid = (lo + hi) / 2
        if ratio(mid) < g / f:
            lo = mid
        else:
            hi = mid
    a = (lo + hi) / 2
    u, v, w = coefficients(a, order)
    frequency = f / u
    assert isclose(v * frequency, g, rel_tol=1e-13)
    return Reading(a, frequency, C * 1e15 / (4 * pi * frequency), w * frequency)


def controls():
    # Synthetic inputs vary the two unknowns independently of the real data.
    for order in range(3):
        for a in (0.001, 0.01, 0.05, 0.09):
            u, v, w = coefficients(a, order)
            for F in (3e14, 2e17, 8e22):
                est = read(u * F, v * F, order)
                assert isclose(est.alpha, a, rel_tol=1e-13)
                assert isclose(est.frequency, F, rel_tol=1e-13)
                assert isclose(est.decay, F * w, rel_tol=1e-13)
                half = read(u * F / 2, v * F / 2, order)
                assert isclose(half.radius_fm, 2 * est.radius_fm, rel_tol=1e-13)
                assert isclose(half.alpha, est.alpha, rel_tol=1e-13)
        for f, g in ((0, 1), (1, 0), (1, 1)):
            try:
                read(f, g, order)
            except ValueError:
                continue
            raise AssertionError("Out-of-range observations accepted")
    f, g = OPTICAL, HYPERFINE
    direct = read(f, g, 0)
    assert isclose(direct.alpha, sqrt(9 * g / (28 * f)), rel_tol=1e-14)
    assert isclose(direct.radius_fm, 27 * C * g * 1e15 / (1792 * pi * f**2), rel_tol=1e-14)
    assert isclose(f * direct.decay / g**2, 12 * (pi**2 - 9) / 49, rel_tol=1e-14)


def main():
    controls()
    print("Input intervals (Hz)", OPTICAL, HYPERFINE)
    print("Order       1/α        ruler (fm)     decay (1/μs)    corner ranges (fm, 1/μs)")
    results = []
    for order in range(3):
        central = read(OPTICAL, HYPERFINE, order)
        # Vary measured inputs over the four error corners. Combine the two
        # quoted hyperfine errors in quadrature for each side separately.
        # No joint confidence level or estimated theory errors are implied.
        samples = [read(f, g, order)
                   for f in (OPTICAL - OPTICAL_ERROR, OPTICAL + OPTICAL_ERROR)
                   for g in (HYPERFINE - HYPERFINE_LO, HYPERFINE + HYPERFINE_HI)]
        r = [s.radius_fm for s in samples]
        d = [s.decay / 1e6 for s in samples]
        print(f"{order:3}     {1/central.alpha:11.6f}    {central.radius_fm:10.6f}    "
              f"{central.decay/1e6:10.6f}       "
              f"{min(r):.4f}–{max(r):.4f}   {min(d):.5f}–{max(d):.5f}")
        results.append((central, r, d))

    # Only now compare against the held-out decay rate and the target length.
    measured_rate, rate_error = 7.0401, 0.0007  # per μs, combined result
    reference_fm = 386.15926744 / 2
    print(f"Check values only     {reference_fm:.8f} fm    {measured_rate} ± {rate_error} /μs")
    q = OPTICAL * (measured_rate * 1e6) / HYPERFINE**2
    leading = 12 * (pi**2 - 9) / 49
    print(f"f d/g² measured {q:.9f}, leading {leading:.9f}, shift {q/leading-1:+.4%}")
    assert q < 0.211 < leading
    assert min(results[0][2]) > measured_rate + rate_error
    for _, r, d in results[1:]:
        assert min(r) < reference_fm < max(r)
        assert min(d) < measured_rate < max(d)
    # Independent evaluation of the n=1,2 term in the optical coefficient.
    def triplet(n):
        return (11 / (4 * n) - 1) / (16 * n**3) + 7 / (48 * n**3)
    assert isclose(triplet(2) - triplet(1), -719 / 3072, rel_tol=1e-15)


if __name__ == "__main__":
    main()
