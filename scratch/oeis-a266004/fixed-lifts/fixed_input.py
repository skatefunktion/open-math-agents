#!/usr/bin/env python3
"""An exact restricted test for one given n. No external dependencies.
No hit never implies absence of other representations.
"""
from math import gcd, isqrt
import sys


def witness(n):
    """Try the positive quadratic coefficients of Section 1, with c >= 0."""
    if n <= 0:
        raise ValueError("n must be positive")
    a = 1
    while a**3 <= n:
        # c^4 < (3+2 sqrt(3))a < 7a whenever k is positive.
        for c in range(a % 2, isqrt(isqrt(7*a))+1, 2):
            k = (3*a*a + 6*a*c**4 - c**8)//4
            if k <= 0:
                continue
            t2, rem = divmod(n-a**3, k)
            if rem:
                continue
            t = isqrt(t2)
            if t*t != t2:
                continue
            x, y, z = c*t, t*t+a, abs(t**3+(3*a-c**4)*t//2)
            assert y**3 == x**4+z*z+n
            return x, y, z
        a += 1
    return None


def crt(a, m, b, q):
    assert gcd(m, q) == 1
    return a + m*((b-a)*pow(m, -1, q) % q)


def isprime(n):
    return n > 1 and all(n % i != 0 for i in range(2, isqrt(n)+1))


def exclude_centers(h, residue, modulus):
    """Construct a represented target in residue mod modulus.
    Return a certificate excluding all integer centers from -h to h.
    The small-modulus seed search is for examples, not an efficient CRT.
    """
    assert h >= 0 and modulus > 0
    r = residue % modulus
    cubes = {pow(y, 3, modulus): y for y in range(modulus)}
    y, z = next((cubes[(r+z*z) % modulus], z) for z in range(modulus)
                if (r+z*z) % modulus in cubes)
    x, m, p = 0, modulus, 5
    primes = {}
    for a in range(-h, h+1):
        while not isprime(p) or (a**3+2) % p == 0 or m % p == 0:
            p += 12
        pp = p*p
        yi = pow(a**3+2+p, pow(3, -1, p*(p-1)), pp)
        x, y, z = crt(x,m,1,pp), crt(y,m,yi,pp), crt(z,m,1,pp)
        m *= pp
        primes[a] = p
        p += 12
    x, y, z = x or m, y+2*m*m, z or m
    n = y**3-x**4-z*z
    assert n > 0 and n % modulus == r
    for a, p in primes.items():
        assert (n-a**3) % (p*p) == p and pow(3,(p-1)//2,p) == p-1
    return n, (x, y, z), primes


def verify():
    for t in range(301):
        n = 343+47*t*t
        assert (t*t+7)**3 == t**4+(t**3+10*t)**2+n
        assert witness(n) is not None
    for p in range(2, 132):
        if not isprime(p):
            continue
        vals = {(a**3+3*a*a*u*u-x**4) % p
                for a in range(p) for u in range(p) for x in (0, 1)
                if (3*a*a+6*a*u*u) % p or (6*a*a*u) % p or (4*x**3) % p}
        assert len(vals) == p
    for m in range(1, 42):
        for r in range(m):
            exclude_centers(4, r, m)
    for t in [1, 337, 673, 1009, 337*673]:
        assert (t-1) % 168 == 0
        for p in range(2, 520):
            if not isprime(p):
                continue
            if p == 2:
                assert t % 8 == 1
                continue
            us = {147*u*u % p for u in range(1, p)}
            assert any((x**4+47*t*t) % p in us and (147 % p or x)
                       for x in range(p)) or any((x**4+47*t*t) % p == 0
                                                  for x in range(1, p))
    print("301 direct examples, local gradients through 131, 861 CRT certificates,")
    print("and local tests through 519 for five products passed.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        verify()
    for arg in sys.argv[1:]:
        n = int(arg)
        ans = witness(n)
        print(n, ans if ans is not None else "No hit in this family. Inconclusive.")
