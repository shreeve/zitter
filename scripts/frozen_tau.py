"""Freeze a common dimensionless test before consulting the Belle II paper.

Target the first published direct Belle II measurement of
B(tau -> mu anti-nu_mu nu_tau) / B(tau -> e anti-nu_e nu_tau).
Compare the central value to each entry. Divide signed differences by the
reported total experimental uncertainty (combine separate statistical and
systematic errors in quadrature). For an upper bound report its distance
only when exceeded. No subsequent fitting, no combining measurements.

This is a check against a separate observable, with prior knowledge of
lepton masses and standard physics. It is neither a blind trial nor a new
prediction of the Standard Model. The first two mass assignments already
conflict with the tau mass. Their purpose is to test discrimination.
Use one common input R = m_mu/m_e from check_lepton_ruler.py, equal weak
couplings, pointlike tree-level V-A decay, massless neutrinos. Ignore
radiative and finite-W effects. Differences in experimental error units
are descriptive, with no theory error assigned.

Primary: the first three modes of a reflected momentum lattice, counting
multiplicities, with mass given by a norm. Reflection of the muon through
the electron gives m_tau <= m_mu + 2 m_e. Use the most permissive numerator
and the smallest allowed denominator separately.
Secondary: three consecutive equally log-spaced masses, then the heavy
branch of the empirical Koide relation. No absolute scale enters.
"""
from math import log, sqrt

R = 206.7682827


def phase(x):
    """12 times the integral of (1-t)^2 (t-x)^2 / t from x to 1."""
    assert 0 <= x <= 1
    if x == 0:
        return 1.0
    if x < 0.5:
        return 1 - 8*x + 8*x**3 - x**4 - 12*x**2*log(x)
    # Expand 1/t in powers of 1-t to avoid cancellation near threshold.
    d = 1 - x
    return sum(24*d**(k+5)/((k+3)*(k+4)*(k+5)) for k in range(64))


def ratio(tau):
    """Masses in units of me."""
    return phase((R/tau)**2) / phase(1/tau**2)


def frozen():
    heavy = (2*(1 + sqrt(R)) + sqrt(3*(1 + R + 4*sqrt(R))))**2
    return {
        "reflected lattice (upper bound)": phase((R/(R+2))**2) / phase(1/R**2),
        "equal log gaps": ratio(R**2),
        "Koide heavy branch": ratio(heavy),
    }


if __name__ == "__main__":
    assert phase(1) == 0 and phase(0) == 1
    for label, value in frozen().items():
        print(f"{label:34s} {value:.12g}")
