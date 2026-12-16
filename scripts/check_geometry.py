"""Numerical checks for the compact geometry tests in paper/geometry.tex.

Mass inputs are the comparison data from check_gap, with HBARC from
check_lepton_ruler. The inequalities are conditional on the action and
spectral hypotheses in the note. Diameters are those of the orbit space.
"""
from math import e, floor, hypot, isclose, pi, sqrt

from check_gap import (INVERSE_ALPHA, ME, ME_ERR, PLANCK, RATIO, RATIO_ERR,
                       TAU, TAU_ERR, check_inputs)
from check_lepton_ruler import HBARC


def scale():
    check_inputs()
    alpha = 1/INVERSE_ALPHA
    q = sqrt(4*pi*alpha)
    kappa = 4*sqrt(pi)/PLANCK
    mass = q / kappa
    assert isclose(mass, PLANCK*sqrt(alpha)/2)
    radius = HBARC/(2*mass)*1e-15
    print(f"pure circle minimum {mass*1e-3:.8g} GeV, length ceiling {radius:.7g} m")
    print(f"minimum / electron {mass/ME:.10g}, squared overlap ceiling {(ME/mass)**2:.10g}")
    assert (ME/mass)**2 < 1e-42
    for t in [1e-9, 0.1, 1, 100]:
        # The constant amplitude circle with unit momentum saturates
        # the unregularized bound. Test the regularized identity also.
        rho = hypot(1, t)
        current, spin = 1/rho, -2/rho
        assert isclose(2*current - spin, 4/rho)
        assert (2*current - spin)**2 <= 16
    print(f"neutral gap ceiling in MeV: {ME:.11g} times (n-1)/n up to 1e-42")


def tower():
    print("n      lower mD        D in metres     upper first scale eV     count below m")
    for n in (2, 3, 4, 5, 6, 7, 8, 10):
        # Use the same conservative overlap as Lean in every dimension.
        span = n*sqrt(10**(84/n)/e**2 - 1)
        assert isclose(e**n * (1+(span/n)**2)**(n/2), 1e42, rel_tol=2e-13)
        limit = span / sqrt(2*(n+1)*(n+2))
        print(f"{n:2d}  {span:15.7g}   {span*HBARC/ME*1e-15:14.7g}    "
              f"{ME*1e6/limit:15.7g}            {floor(limit):d}")
        if n == 6:
            assert span > 22_000_000
            assert limit > 2_000_000
            assert 22_000_000 * HBARC / (ME + 5*ME_ERR)*1e-15 > 8.49e-6
            assert (ME + 5*ME_ERR) * 1e6 / 2_000_000 < 0.256


def families():
    assert 206 < RATIO - 5*RATIO_ERR < RATIO + 5*RATIO_ERR < 207
    assert 3470 < (TAU-5*TAU_ERR)/(ME+5*ME_ERR)
    assert (TAU+5*TAU_ERR)/(ME-5*ME_ERR) < 3480
    tau = TAU/ME
    assert tau > 17+16*RATIO
    # After seeing both masses, solve for the line that realizes
    # the smallest possible step counts. Use p=(p0, bulk), v=(step, 0).
    # The fit illustrates sharpness. No charge law is imposed here.
    n, k = 4, 67
    step = sqrt(((tau**2-1)/k - (RATIO**2-1)/n)/(k-n))
    p0 = ((RATIO**2-1)/n - n*step**2)/(2*step)
    bulk = sqrt(1-p0**2)

    def mass(i):
        return hypot(p0+i*step, bulk)

    assert isclose(mass(0), 1) and isclose(mass(n), RATIO) and isclose(mass(k), tau)
    assert all(mass(i) < mass(k) for i in range(-66, 67))
    assert mass(-67) > mass(k) and mass(68) > mass(k)
    print(f"fitted line: step {step:.11g}, p0 {p0:.11g}, bulk {bulk:.11g}")
    print(f"before filtering: electron #1, muon #{1+sum(mass(i) < mass(n) for i in range(-66, 67))}, "
          f"tau #134, in units of electron mass")


if __name__ == "__main__":
    scale()
    tower()
    families()
