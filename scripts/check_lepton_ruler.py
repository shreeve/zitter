"""Check two charged-lepton hypotheses and three symmetric sextic examples.

Inputs and references
  https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=46
  https://pdg.lbl.gov/2026/listings/rpp2026-list-tau.pdf#page=1
  https://pdg.lbl.gov/2026/listings/rpp2026-list-muon.pdf#page=1
  https://arxiv.org/pdf/1301.4143#page=2
The ratio contains information about the electron. It carries no length unit.
The empirical Koide rule and phase are tested separately. The integer examples
were designed using the data. Their coefficients are not predictions.
"""
from fractions import Fraction
from itertools import permutations
from math import atan, cos, isclose, log, pi, prod, sqrt

# The tau supplies the dimensional scale. Use the ratio directly, not the
# muon mass in MeV which is itself obtained using the electron mass.
RATIO = 206.7682827
RATIO_ERR = 0.0000046
TAU = 1776.93  # MeV
TAU_ERR = 0.09
HBARC = 6.62607015e-34 * 299_792_458 * 1e15 / (2 * pi * 1.602176634e-13)  # MeV fm
EXPONENTS = ((6, 0, 0), (5, 1, 0), (4, 2, 0), (4, 1, 1),
             (3, 3, 0), (3, 2, 1), (2, 2, 2))
EXACT = (-305, -1151, -1149, 1150, 1151, -1151, 1148)
TIGHT = (-888, -3342, -3342, 3343, 3342, -3343, 3339)
RELAXED = (-3, -14, -13, 11, 14, -14, 13)


def koide(v):
    """Square root of the largest mass in units of the smallest."""
    return 2 * (1 + v) + sqrt(3 * (1 + v * v + 4 * v))


def shape(v, w):
    s = 1 + v + w
    return 6 * (v + v * w + w) / s**2 - 1, 12 * v * w / s**3


def orbit_value(t, masses):
    """Evaluate from the actual monomials, independently of the reduction."""
    return sum(c * prod(u**j for u, j in zip(masses, terms))
               for c, pattern in zip(t, EXPONENTS)
               for terms in sorted(set(permutations(pattern))))


def multipliers(t):
    a, b, c, d, e, f, g = t
    linear = 24*a + b - 8*c + 3*d - 3*e + f
    spread = -12*a + 7*b + 4*c - 3*d - 3*e + f
    curvature = 3*a - 3*b - 3*c + 3*d + 3*e - 3*f + g
    return linear, spread, curvature


def vertex(t, v, w):
    linear, spread, curvature = multipliers(t)
    delta, x = shape(v, w)
    return linear + spread * delta + curvature * x


def root(fun, lo, hi):
    sign = 1 if fun(hi) > 0 else -1
    assert sign * fun(lo) < 0 < sign * fun(hi)
    for _ in range(80):
        mid = (lo + hi) / 2
        if sign * fun(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def check_path(coeff, v, w):
    """Keep sum and pair sum exactly fixed and move the electron coordinate."""
    assert multipliers(coeff)[2] > 0
    assert abs(vertex(coeff, v, w)) < 1e-10
    # Test the quadratic on rational triples, including all seven basis terms.
    for t in [coeff] + [tuple(int(i == j) for j in range(7)) for i in range(7)]:
        for i in range(1, 9):
            x, y, z = Fraction(i, 9), Fraction(7 + i, 5), Fraction(17 + 2*i, 3)
            s, p, r = x + y + z, x*y + y*z + z*x, x*y*z
            a, b, c, _, e, _, _ = t
            u, b1, n = multipliers(t)
            const = (a*(s**6 - 6*s**4*p + 9*s**2*p**2 - 2*p**3)
                     + b*(s**4*p - 4*s**2*p**2 + 2*p**3)
                     + c*(s**2*p**2 - 2*p**3) + e*p**3)
            expected = const + ((u-b1)*s**3/6 + b1*s*p)*r + n*r*r
            assert orbit_value(t, (x, y, z)) == expected
    base = orbit_value(coeff, (1, v, w))
    for dx in (-0.3, -0.1, -0.01, 0.01, 0.1, 0.3):
        x = 1 + dx
        total = v + w - dx
        pair = v + w + v*w - x*total
        diff = sqrt(total*total - 4*pair)
        y, z = (total-diff)/2, (total+diff)/2
        assert 0 < x < y < z
        excess = orbit_value(coeff, (x, y, z)) - base
        expected = multipliers(coeff)[2] * (x*y*z - v*w)**2
        assert excess > 0 and isclose(excess, expected, rel_tol=2e-6)


def main():
    # The extra phase rule alone with Koide fixes the two ratios.
    x, y, z = ((1 + sqrt(2)*cos(2/9 + k*2*pi/3))**2 for k in (1, 2, 0))
    ratio = y / x
    print(f"Phase 2/9 gives R={ratio:.10f}, measured {RATIO:.7f} ± {RATIO_ERR:.7f}")
    print(f"Deficit needed {(1-RATIO/ratio)*1e6:.6f} ppm "
          f"({(ratio-RATIO)/RATIO_ERR:.1f} reported errors)")
    assert 206.7703159 < ratio < 206.7703161
    assert isclose(z / x, koide(sqrt(ratio))**2, rel_tol=1e-13)

    # Use the dimensionless mass ratio and tau instead, with a free phase.
    v = sqrt(RATIO)
    w = koide(v)
    phase = atan(sqrt(3)*(v-1)/(2*w-v-1))
    energy = TAU / w**2
    ruler = HBARC / (2 * energy)
    corners = [HBARC * koide(sqrt(RATIO+j*RATIO_ERR))**2 / (2 * (TAU+i*TAU_ERR))
               for j in (-1, 1) for i in (-1, 1)]
    print(f"Required phase {phase:.12f} rad, inferred rest energy {energy:.10f} MeV")
    print(f"Conditional ruler {ruler:.8f} fm, input corners "
          f"{min(corners):.6f}–{max(corners):.6f} fm")
    print(f"Central normalized product {shape(v, w)[1]/12:.12f}")

    # All three coefficient sets are fits on the fixed-sum, fixed-spread circle.
    assert 41*15833 - 392*1656 == 1
    assert Fraction(392, 15833) < Fraction(433, 17489) < Fraction(41, 1656)
    assert multipliers(EXACT)[::2] == (-433, 17489)
    assert multipliers(RELAXED) == (-5, -203, 202)
    ve = root(lambda u: vertex(EXACT, u, koide(u)), 14.37943845, 14.37944050)
    we = koide(ve)
    assert 206.76825 < ve**2 < 206.76831
    check_path(EXACT, ve, we)
    print(f"Exact Koide fit, height {max(map(abs, EXACT))}, R={ve**2:.10f}, "
          f"offset {(ve**2-RATIO)/RATIO_ERR:+.2f} reported errors")
    assert 433*33322 - 825*17489 == 1
    assert Fraction(825, 33322) < Fraction(1258, 50811) < Fraction(433, 17489)
    assert multipliers(TIGHT)[::2] == (-1258, 50811)
    vt = root(lambda u: vertex(TIGHT, u, koide(u)), 14.379439424, 14.37943974)
    assert abs(vt**2 - RATIO) < RATIO_ERR
    check_path(TIGHT, vt, koide(vt))
    print(f"Tight Koide fit, height {max(map(abs, TIGHT))}, R={vt**2:.10f}, "
          f"offset {(vt**2-RATIO)/RATIO_ERR:+.2f} reported errors")
    vr = 14.379439582
    wr = root(lambda t: vertex(RELAXED, vr, t), 58.969221, 58.969229)
    assert 206.76825 < vr**2 < 206.76831
    check_path(RELAXED, vr, wr)
    print(f"Relaxed fit, height {max(map(abs, RELAXED))}, R={vr**2:.10f}, "
          f"spread offset {1e6*shape(vr, wr)[0]:.6f} ppm")

    # Reveal the mass only for calibration and the tau cross-check.
    reference = 0.51099895069
    r0 = HBARC / (2 * reference)
    assert min(corners) < r0 < max(corners)
    assert 58.9676 < sqrt((TAU - TAU_ERR) / reference)
    assert sqrt((TAU + TAU_ERR) / reference) < 58.9708
    print(f"Reference ruler {r0:.8f} fm, half/full spin thickness bounds "
          f"{sqrt(1 - log(2))*r0:.5f}, {sqrt(2)*r0:.5f} fm")
    print(f"Tau energies using reference electron mass (MeV) "
          f"Koide {reference*w*w:.6f}, relaxed example {reference*wr*wr:.6f}")


if __name__ == "__main__":
    main()
