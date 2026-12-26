"""Finite arithmetic checks for InertModulus.tex. Python 3.9+, no packages.

These tests check identities. Analytic estimates are not inferred from the tests.
"""

from collections import Counter
from functools import lru_cache
from math import gcd


def divisors(n):
    return [m for m in range(1, n + 1) if n % m == 0]


@lru_cache(None)
def mu(n):
    if n == 1:
        return 1
    return -sum(mu(m) for m in divisors(n) if m < n)


@lru_cache(None)
def ram_table(l):
    return [sum(d * mu(l // d) for d in divisors(gcd(l, t))) for t in range(l)]


def ram(l, t):
    return ram_table(l)[t % l]


@lru_cache(None)
def roots(l, j):
    return Counter(pow(t, j, l) for t in range(l))


@lru_cache(None)
def ftable(l, j):
    table = [0] * l
    for d in divisors(l):
        m = mu(l // d)
        rs = roots(d, j)
        for t in range(l):
            table[t] += m * rs[t % d]
    return table


def legendre(d, p):
    v = pow(d, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def split_moduli(p, q):
    assert gcd(p, q) == 1
    full = {a + b*q for a in range(q) if gcd(a, q) == 1 for b in range(p)}
    long = {a for a in range(p*q) if gcd(a, p*q) == 1}
    short = {p*a for a in range(q) if gcd(a, q) == 1}
    assert not long & short and long | short == full
    for d in range(p*q):
        assert ram(q, d) + ram(p*q, d) == (p * ram(q, d//p) if d % p == 0 else 0)


def test():
    prime_list = (11, 23, 47, 59)
    count = 0
    for p in prime_list:
        assert p % 12 == 11 and all(roots(p, 3)[d] == 1 for d in range(p))
        for j in (2, 4):
            assert ftable(p, j) == [legendre(d, p) for d in range(p)]
        for q in range(1, min(19, p)):
            split_moduli(p, q)
            for j in (2, 4):
                for d, f in enumerate(ftable(p*q, j)):
                    assert f == ftable(q, j)[d % q] * legendre(d, p)
                    count += 1
                for d in (-1234, -1, 0, 1, p, q, 4974):
                    assert sum(ram(p*q, d-u**j) for u in range(p*q)) == (
                        p*q * ftable(q, j)[d % q] * legendre(d, p)
                    )
    print("Inert-prime splitting and", count, "coordinate-plane residue identities passed.")
    for l in (3, 5, 7, 11, 13):
        for a in range(2, 5):
            m = l**a
            small = m // l
            assert all(d % small == 0 or val == 0 for d, val in enumerate(ftable(m, 2)))
    print("Odd prime-power support for exponents two through four passed.")
    for x in range(1, 9):
        for n in (1, 2, 7, 17, 4974):
            T = x**4 + n
            for m in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
                val = sum(ftable(m, 2)[(y**3 - T) % m] for y in range(m))
                if 3*T % m:
                    assert val**2 <= 4*m
    print("Small-prime quadratic character mean checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    test()
