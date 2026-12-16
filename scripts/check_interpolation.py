"""High-precision check of the dispersion and interpolation formulas.

Requires only mpmath. No imports from check_chains.py. The only data taken
from that program are the trial nodes (printed by --weights 8 and 11).
Use the closed one-loop functions, divided differences for interpolation and
tanh-sinh quadrature. This is a numerical diagnostic, not an interval proof.
"""

from itertools import pairwise

from mpmath import mp

# Decimal strings avoid losing precision before the working context is set.
NODES = {
    8: (
        "0.23765392745365316",
        "0.20266370357535995",
        "0.15071820781518344",
        "0.091475859653514111",
        "0.038677598839659849",
        "0.0071881068561802592",
        "1.865331923581017e-06",
    ),
    11: (
        "0.24351286836834338",
        "0.22456719509664094",
        "0.19471758446288723",
        "0.15658570323457999",
        "0.11391826944729774",
        "0.071638999506405815",
        "0.035644744134560744",
        "0.011557390997961992",
        "0.0014061671332745935",
        "5.2445974578479626e-10",
    ),
}


def kernel(v):
    """Magnetic kernel from factoring 1-r+v*r^2 = (1-x*r)(1-y*r)."""
    h = mp.sqrt(1 - 4 * v)
    if not h:
        return 32 * mp.log(2) - 22
    x = (1 + h) / 2
    y = v / x

    def f(x, y):
        # x * integral_0^1 r^2(1-r)/(1-x*r) dr, with y=1-x.
        if x < mp.mpf("0.01"):
            return x * mp.hyp2f1(1, 3, 5, x) / 12
        return (y * (mp.log(y) + x + x * x / 2) + x**3 / 3) / x**3

    return (f(x, y) - f(y, x)) / h


def interpolate(nodes):
    """Newton form of the polynomial taking values kernel(b) at the nodes b."""
    coeff = [kernel(v) for v in nodes]
    for k in range(1, len(nodes)):
        for j in range(len(nodes) - 1, k - 1, -1):
            coeff[j] = (coeff[j] - coeff[j - 1]) / (nodes[j] - nodes[j - k])

    def evaluate(v):
        p = coeff[-1]
        for j in range(len(nodes) - 2, -1, -1):
            p = p * (v - nodes[j]) + coeff[j]
        return p

    return evaluate


def phi(x):
    """Spacelike Phi for one species, with its convergent series at small x."""
    if not x:
        return mp.zero
    a = 4 / x
    if a >= 100:
        return mp.hyp3f2(1, 1, 3, 2, mp.mpf(7) / 2, -1 / a) * x / 5
    z = mp.sqrt(1 + a)
    return a - mp.mpf(5) / 3 + z * (2 - a) / 2 * (2 * mp.log(1 + z) - mp.log(a))


def boundary(t, masses):
    """Upper boundary in the inverse mass variable v=exp(-t)/4.

    The square root is negative imaginary when the channel is closed.
    The logarithm is arranged to avoid subtracting two nearby numbers.
    """
    h = mp.zero
    for d in masses:
        a = mp.exp(-t) / d
        z = mp.sqrt(1 - a).conjugate()
        h += -a - mp.mpf(5) / 3 + z * (2 + a) / 2 * (2 * mp.log(1 + z) - mp.log(a) + mp.j * mp.pi)
    return h


def crossings(jump, masses):
    """Find sign changes of the imaginary part without fitting a phase."""
    mesh = sorted(
        {
            mp.mpf("1e-18"),
            *[mp.mpf(i) / 10 for i in range(1, 321)],
            *(-mp.log(b) for b in masses[1:]),
        }
    )
    values = [jump(t) for t in mesh]
    return [
        mp.findroot(jump, (p, q), solver="anderson", tol=mp.mpf("1e-50"), maxsteps=120)
        for p, q, y, z in zip(mesh, mesh[1:], values, values[1:])
        if y * z < 0
    ]


def crosscheck(power):
    masses = [mp.mpf(1), mp.mpf("0.00483633170") ** 2, mp.mpf("0.000287585") ** 2]
    inverse = mp.mpf("137.035999206")
    nodes = list(map(mp.mpf, NODES[power]))
    correction = interpolate(nodes)

    def jump(t):
        return (boundary(t, masses) ** power).imag / mp.pi

    def magnet(t):
        # Integrate the two real answers at the same abscissas.
        v = mp.exp(-t) / 4
        j = v * jump(t)
        a = kernel(v)
        return mp.mpc(a * j, (a - correction(v)) * j)

    def fold(t):
        # Direct spacelike answer, avoiding all spectral information.
        x = 4 * mp.sinh(t / 2) ** 2
        h = mp.fsum(phi(d * x) for d in masses)
        return mp.exp(-2 * t) * h**power

    cuts = crossings(jump, masses)
    assert len(cuts) == {8: 11, 11: 10}[power]
    edges = sorted(
        {
            mp.zero,
            *(-mp.log(b) for b in masses),
            *(-mp.log(4 * v) for v in nodes),
            *cuts,
            30,
            60,
            110,
            190,
        }
    )
    # These panels split both the spectral zeros and the interpolation nodes.
    values = [mp.quad(magnet, [a, b], maxdegree=6) for a, b in pairwise(edges)]
    direct = mp.quad(fold, [0, 1, 5, 10, 20, 40, 80, 155], maxdegree=6)
    integral = mp.fsum(values)
    raw = mp.fsum(abs(v.real) for v in values) / direct
    candidate = mp.fsum(abs(v.imag) for v in values) / direct
    term = direct / (mp.pi * inverse) / (3 * mp.pi * inverse) ** power
    error = max(abs(integral.real / direct - 1), abs(integral.imag / direct - 1))
    print(
        f"m={power} T={mp.nstr(term, 20)} raw={mp.nstr(raw, 16)} "
        f"interpolated={mp.nstr(candidate, 16)} relative discrepancy={mp.nstr(error, 4)}"
    )
    assert error < mp.mpf("1e-32")
    expected = {8: ("491.528217581", "1.02339496591"), 11: ("40739.225681", "1")}[power]
    for result, value in zip((raw, candidate), expected):
        assert abs(result / mp.mpf(value) - 1) < mp.mpf("1e-11")


def main():
    with mp.workdps(58):
        for v in map(mp.mpf, ["0.25", "0.16", "0.00001", "1e-12"]):
            reference = mp.quad(lambda r, v=v: (1 - r) * r * r / (1 - r + v * r * r), [0, 1])
            assert abs(kernel(v) - reference) < mp.mpf("1e-48")
        for x in map(mp.mpf, ["1e-12", "0.039", "0.041", "1", "1e6"]):
            reference = mp.quad(lambda u, x=x: 6 * u * (1 - u) * mp.log1p(x * u * (1 - u)), [0, 1])
            assert abs(phi(x) / reference - 1) < mp.mpf("1e-48")
        for power in NODES:
            crosscheck(power)


if __name__ == "__main__":
    main()
