"""Independently reconstruct the three forms and check all six integral lattices.

Uses only the Python standard library. Run with Python 3 in the directory
containing A266004Universal.lean, or pass its path as the first argument.
The sieve that suggested the constants is unnecessary for verification.
"""
from fractions import Fraction as Q
from math import comb, gcd
from pathlib import Path
import sys

# Polynomial coefficients are stored in increasing degree.
def add(*terms):
    out = [Q(0)] * max(len(g) for g in terms)
    for g in terms:
        for i, z in enumerate(g):
            out[i] += z
    return out


def scale(a, f):
    return [a * x for x in f]


def mul(f, g):
    out = [Q(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i+j] += a * b
    return out


def power(f, n):
    result = [Q(1)]
    for _ in range(n):
        result = mul(result, f)
    return result


def linear_sub(f, slope, offset):
    return [sum(c * comb(i, j) * slope**j * offset**(i-j)
                for i, c in enumerate(f) if i >= j) for j in range(len(f))]


def integral(f):
    assert all(a.denominator == 1 for a in f)
    return [int(a) for a in f]


def residual(x, y, z):
    return add(power(y, 3), scale(-1, power(x, 4)), scale(-1, power(z, 2)))


def render(f):
    out = ""
    for j, c in reversed(list(enumerate(f))):
        k = len(f) - 1 - j
        out += ("-" if c < 0 else "+" if out else "") + str(abs(c))
        for name, p in (("t", j), ("v", k)):
            if p:
                out += "*" + name + (f"^{p}" if p > 1 else "")
    return out


def main():
    theta = Q(133, 22)
    lam = 1 / (1 + theta**2)
    P, b = -17178, 1713558
    a, R, s = Q(-251, 818), Q(2640, 3709), Q(249077, 669124)
    assert Q(b**2, P**3) == Q(-1664558401, 2873553018)
    x0 = [b, a*P, 0, 1]
    y0 = [s*P**2, R*b, P, 0, 1]
    f = scale(1 / (1-lam), add(power(y0, 3), scale(-lam, power(x0, 4))))
    z0 = [Q(0)]*6 + [Q(1)]
    for i in range(5, -1, -1):
        z0[i] = (f[6+i] - power(z0, 2)[6+i])/2
    c, d = (22*18173)**2, 22**2*18173**3
    e = theta*c**2
    assert c**4 == lam*d**3 and e**2 == (1-lam)*d**3
    forms = [integral(scale(k, linear_sub(g, 1, -32)))
             for g, k in zip((x0, y0, z0), (c, d, e))]
    x, y, z = forms
    M = 2**4*3**4*7**2*17**9
    D = 2*11*1069
    K = M*D**12
    assert residual(x, y, z) == [0, K] + [0]*11
    path = Path(sys.argv[1] if len(sys.argv) > 1 else "A266004Universal.lean")
    source = "".join(path.read_text().split())
    assert f"defK:Int:={K}" in source and f"defM:Int:={M}" in source
    for name, g in zip("XYZ", forms):
        assert f"def{name}(tv:Int):Int:={render(g)}" in source

    for i in (0, -1):
        assert gcd(gcd(x[i], y[i]), z[i]) == (2*11*17*1069)**2
    for p in (3, 7, 11, 17, 1069, 2):
        g = y if p == 2 else x
        k = 1 if p in (3, 7) else p**2
        assert all(c % k == 0 for c in g)
        assert all((g[i]//k) % p != 0 for i in (0, -1))
    for p, g, ok in [(11, y, {2, 7}), (1069, x, {488, 859, 887})]:
        roots = {t for t in range(p)
                 if sum((a//p**2)*t**i for i, a in enumerate(g)) % p == 0}
        assert roots == ok

    residues = [r for r in range(D) if r % 2 and r % 11 in (2, 7)
                and r % 1069 in (488, 859, 887)]
    assert residues == [887, 7273, 7971, 15825, 15853, 22937]
    print(f"K = {K}\nM = {M}\nD = {D}")
    for r in residues:
        reduced = [integral(scale(Q(1, D**(len(g)-1)), linear_sub(g, D, r)))
                   for g in forms]
        assert residual(*reduced) == [M*r, M*D] + [0]*11
        assert all(c > 0 for g in reduced for c in g)
        if r == 887:
            for name, g in zip("XYZ", reduced):
                assert f"defreduced{name}(tv:Int):Int:={render(g)}" in source
        print(f"r = {r}, progression n = {M*D} t + {M*r}")
    print("Exact coefficient and lattice checks passed.")


if __name__ == "__main__":
    main()
