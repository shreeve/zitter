"""Recheck the Debye certificates and the catalogue using integers.

Run with Python 3.10 or later, standard library only. No phase solver is
called. This is a second arithmetic check, not a substitute for the Lean
proof of why the signs imply a binding or exclusion statement.

The polynomials here have ascending coefficients. span() uses a single
homogeneous change of variable on each compact segment. Lean instead
checks an affine change followed by reversal and translation.
"""

import re
from ast import literal_eval
from fractions import Fraction
from itertools import pairwise, zip_longest
from math import comb
from pathlib import Path


def add(*polys):
    return list(map(sum, zip_longest(*polys, fillvalue=0)))


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def scale(a, p):
    return [a * v for v in p]


def diff(p):
    return [a * i for i, a in enumerate(p) if i > 0]


def value(p, x):
    y = 0
    for c in p[::-1]:
        y = y * x + c
    return y


def positive(p):
    return p and p[0] > 0 and min(p) >= 0


def span(p, a, b=None, den=256):
    # Homogeneous form of p((a+b t)/(den*(1+t))) for t>=0.
    # Omitting b uses (a+t)/den.
    c = [p[-1]]
    for i, v in enumerate(p[-2::-1], 1):
        c = add(
            mul(c, [a, 1 if b is None else b]),
            scale(den**i * v, [1] if b is None else [comb(i, j) for j in range(i + 1)]),
        )
    return positive(c) and (b is None or c[-1] > 0)


def defect(p, q, u, v, s, k, M, w, L):
    wave = add(scale(M, mul(p, p)), scale(w, mul(q, q)))
    cross = add(mul(diff(p), q), scale(-1, mul(p, diff(q))))
    grad = add(
        scale(2 * k * M, mul(p, q)), [0] + add(scale(2 * L, mul(q, q)), scale(M, cross))
    )
    return scale(s, add(mul(u, wave), mul(v, grad)))


def check(p, q, u, v, nodes, cuts, s, k, M, w, L, t, j, n):
    assert L > 0
    assert (M, j) == (10**10, 10**16) and w >= 0
    assert s in (-1, 1) and k != 0 and len(nodes) == n
    assert p[0] > 0 and (abs(q[0]) <= p[0] if k < 0 else 10 * p[0] < -q[0]), "start"
    assert u[0] == v[0] and positive(v), "Padé denominator"
    assert (
        min(scale(s, add(mul(u, diff(v)), scale(-1, mul(add(u, diff(u)), v))))) >= 0
    ), "Padé sign"
    a = 0
    r = defect(p, q, u, v, s, k, M, w, L)
    for b in cuts:
        assert a < b and span(r, a, b), ("defect", a, b)
        a = b
    assert span(r, a), ("defect", a)
    a = 0
    for b, c in nodes:
        assert a <= b < c and span(p, a, b) and span(q, b, c), ("node", a, b, c)
        p, q = scale(-1, p), scale(-1, q)
        a = c
    assert a <= 256 * j and span(p, a), "last branch"
    assert t == max(0, -k * M - M // 2) - (s == -1)
    assert s * (L * j * value(q, j) - t * value(p, j)) * value(p, j) >= 0, "end"
    if s == -1:
        margin = -t * (2 * t + (2 * k + 1) * M)
        assert abs(t) <= L * j and margin > 0 and 8 * M * L <= margin * j, "tail"


ROOT = Path(__file__).resolve().parents[1] / "Zitter"
BOUND = re.compile(
    r"^def (\w+) : Witness where\s+"
    r"p :=\s+(\[[^]]+\])\s+q :=\s+(\[[^]]+\])\s+"
    r"num :=\s+(\[[^]]+\])\s+den :=\s+(\[[^]]+\])\s+"
    r"nodes := (\[[^]]*\])\s+cuts := (\[[^]]*\])\s+"
    r"theorem \1_checked :\s+verify \1 \((-?\d+)\) \((-?\d+)\) "
    r"(\d+) (\d+) (\d+)\s+\((-?\d+)\) (\d+) (\d+) = true",
    re.MULTILINE,
)


def certificates():
    out = {}
    bands = {}
    for name in sorted(ROOT.glob("BoundCert*.lean")):
        raw = name.read_text()
        matches = list(BOUND.finditer(raw))
        assert len(matches) == raw.count(": Witness where"), name
        for m in matches:
            data = [literal_eval(x) for x in m.groups()[1:7]]
            args = list(map(int, m.groups()[7:]))
            try:
                check(*data, *args)
            except AssertionError as e:
                raise ArithmeticError(m[1], *e.args) from e
            s, k, M, w, L, _, _, n = args
            if name.stem.startswith("BoundCertRange"):
                band = name.stem[-1]
                assert m[1] == ("floor" if s == -1 else "ceiling") + band
                assert (band, s) not in bands
                bands[band, s] = (k, n, Fraction(w, M), Fraction(L, M))
                continue
            zl, zh = Fraction(189731166, 10**9), Fraction(189731170, 10**9)
            assert s * (M * (zl if s == 1 else zh) ** 2 - w) >= 0
            assert w == (359979150 if s == 1 else 359979170)
            key = (k, n, s)
            assert key not in out
            out[key] = Fraction(L, M)
    check_ranges(bands)
    return out


def check_ranges(bands):
    """Cover every 0 < z < 1. For the positive kappa lower bound below
    0.1 we use the charge-order theorem to extend the value at the
    right endpoint. This step is analytic and is proved in Lean.
    """
    splits = [Fraction(q, 1000) for q in (0, 155, 170, 185, 220, 350, 700, 1000)]
    assert len(bands) == 14
    p_ratio, s_ratio = Fraction("0.9947"), Fraction("0.70585")
    for band, (a, b) in zip("ABCDEFG", pairwise(splits)):
        k, n, w, lo = bands.pop((band, -1))
        l, m, u, hi = bands.pop((band, 1))
        assert w == b * b and u == a * a
        if band in "AB":
            assert (k, n, l, m) == (1, 0, -2, 0)
            assert b >= Fraction(1, 10) and lo > p_ratio * hi
        else:
            assert (k, n, l, m) == (-2, 0, -1, 1)
            assert a >= Fraction(1, 10) and hi < s_ratio * lo
    error = Fraction("0.0025")
    high = Fraction("4.5342")
    assert (high - error) * p_ratio > Fraction("4.5047") + error
    assert (high + error) * s_ratio < Fraction("3.2048") - error
    print("14 auxiliary certificates in 7 charge intervals verified")


def published(raw, name):
    return literal_eval(
        raw.split("def " + name + " : List ℕ :=", 1)[1].split("]", 1)[0].strip() + "]"
    )


def main():
    if not __debug__:
        raise SystemExit("Run without -O so all assertions execute.")
    intervals = certificates()
    raw = (ROOT / "BoundCertCatalogue.lean").read_text()
    cases = re.findall(r"⟨(\d+), (true|false), (\d+), (\d+), (\d+)⟩", raw)
    labels = [
        (i // 2, i % 2 == 1, m - (i + 1) // 2)
        for m in range(5)
        for i in range(2 * m + 1)
    ]
    assert len(intervals) == 50 and len(cases) == len(labels) == 25
    audit = (ROOT / "BoundCertAudit.lean").read_text()
    rounded = published(audit, "rounded4")
    reference = published(audit, "reference4")
    assert len(rounded) == 25 and len(reference) == 23
    print("state     k   n       lower       upper    nearest    input")
    counts = [0, 0, 0]
    for i, ((l, flip, n, lo, hi), label) in enumerate(zip(cases, labels)):
        l, flip, n = int(l), flip == "true", int(n)
        assert (l, flip, n) == label
        k = (l + 1) * (1 if flip else -1)
        a, b = int(lo), int(hi)
        assert 0 < a < b <= a + 3
        assert intervals.pop((k, n, -1)) == Fraction(a, 10**6)
        assert intervals.pop((k, n, 1)) == Fraction(b, 10**6)
        assert 100 * rounded[i] - 50 < a < b <= 100 * rounded[i] + 50
        ref = ""
        if i < len(reference):
            val = 100 * reference[i]
            ref = f"{val / 1e6:8.4f}"
            for j, s in enumerate([50, 100, 1000]):
                if val + s < a or b + s <= val:
                    counts[j] += 1
                else:
                    assert val - s < a and b <= val + s
        orbital = l + int(flip)
        state = f"{orbital + n + 1}{'SPDFG'[orbital]}{2 * l + 1}/2"
        print(
            f"{state:8s} {k:3d} {n:3d} {a / 1e6:11.6f} {b / 1e6:11.6f} {rounded[i] / 1e4:10.4f} {ref}"
        )
    assert not intervals and counts == [21, 20, 7]
    print("50 certificates verified, 25 ordered labels covered")
    print("Differences above 0.00005, 0.0001, 0.001 in the 23 comparisons", *counts)


if __name__ == "__main__":
    main()
