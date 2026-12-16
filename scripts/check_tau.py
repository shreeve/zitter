"""Compare the unchanged frozen protocol with Belle II, Eq. (6.1).
https://arxiv.org/pdf/2405.14625#page=17
https://arxiv.org/pdf/1310.7922#page=4

The target was public. The three values were written to Git before
consulting this paper for the test. Known lepton masses informed the
exercise. Signed differences in reported error units are descriptive.
"""
from hashlib import sha256
from math import exp, fsum, hypot, isclose, log
from pathlib import Path

import frozen_tau
from check_gap import ME, TAU
from check_lepton_ruler import koide

# SHA-256 of the file in 56d947db431be8436ba3538cf133eb734f6ee1cc.
FROZEN_DIGEST = "4ad270329fa6926f93e18509e7b7090dc53a7cfc9cd3d2c4dff7428d943f8a66"
MEASURED, STAT, SYST = 0.9675, 0.0007, 0.0036


def integrate(x, n):
    """Composite Simpson in u with t = x exp(u log(1/x)).
    The Jacobian cancels 1/t, including for very light daughters.
    """
    assert 0 < x <= 1 and n > 0 and n % 2 == 0
    span = -log(x)

    def term(i):
        t = exp(-span*(n-i)/n)
        return (4 if i % 2 else 2) * ((1-t)*(t-x))**2

    # The two endpoint terms vanish exactly.
    return 4*span/n * fsum(term(i) for i in range(1, n))


def check():
    assert sha256(Path(frozen_tau.__file__).read_bytes()).hexdigest() == FROZEN_DIGEST
    r = frozen_tau.R
    predictions = frozen_tau.frozen()
    uncertainty = hypot(STAT, SYST)
    print(f"Belle II {MEASURED:.7f} +- {uncertainty:.8f}")
    heavy = koide(r**0.5)**2
    for n in (32768, 65536):
        def phase(x):
            p = integrate(x, n)
            assert isclose(p, frozen_tau.phase(x), rel_tol=2e-12), (x, p)
            if x < 1:
                assert 0.4*(1-x)**5 <= p <= 0.4*(1-x)**5/x
            return p

        tests = [
            phase((r/(r+2))**2) / phase(1/r**2),
            phase(1/r**2) / phase(1/r**4),
            phase((r/heavy)**2) / phase(1/heavy**2),
        ]
        for calc, value in zip(tests, predictions.values(), strict=True):
            assert isclose(calc, value, rel_tol=4e-12), (calc, value)
    assert 0 < tests[0] < 2e-9 and 0.9998 < tests[1] <= 1
    assert 0.9725 < tests[2] < 0.9726
    for index, (name, value) in enumerate(predictions.items()):
        distance = (value - MEASURED)/uncertainty
        if index == 0:
            assert MEASURED > value
        print(f"{name:34s} {value:.12g}   {distance:+.4f} error units")

    # Only after the comparison, insert the measured tau mass.
    control = frozen_tau.ratio(TAU/ME)
    assert isclose(control, integrate((r*ME/TAU)**2, 65536)
                   / integrate((ME/TAU)**2, 65536), rel_tol=4e-12)
    offset = abs(control-tests[2])/uncertainty
    assert offset < 0.001
    print(f"measured masses, tree control      {control:.12g}")
    print(f"control vs Koide: {offset:.6f} error units")
    print(f"Koide tau {heavy*ME:.9f} MeV, measured tau {TAU:.4f} MeV")


if __name__ == "__main__":
    check()
