"""Try a prime square d=p^2 at a specified n. Standard Python 3.9+.

This is an exact finite test for the family in PrimeSquare.tex.
Failing the test has no implication for unrestricted triples.
"""
from math import gcd, isqrt
from argparse import ArgumentParser


def primes(k):
    flags = bytearray([1])*(k+1)
    for p in range(2, k+1):
        if flags[p]:
            yield p
            for j in range(p*p, k+1, p):
                flags[j] = 0


def certificates(n, x=1):
    if n < 1 or x < 1:
        raise ValueError("positive n and x required")
    for p in primes(isqrt(isqrt(16*n))//x):
        t = (x*p)**4
        if 2*t < n or n % p == 0:
            continue
        b = 1
        while b**16 <= n:
            q, r = divmod(n+t-b**3, 3*b*b)
            if not r and q >= 1:
                u = isqrt(q)
                if u*u == q and gcd(u,b) == 1:
                    y, z = 4*u*u+b, 8*u**3+3*b*u
                    if gcd(p, y*z) == 1:
                        d = p*p
                        assert y**3 == n+x**4*d**2+z**2 == n+t+z**2
                        assert gcd(y,z) == gcd(p,n*y*z) == 1
                        yield dict(n=n, x=x, p=p, b=b, u=u, d=d, X=x*p, y=y, z=z)
            b += 2


def check():
    for ell in primes(101):
        vals = {(b**3+3*b*b*u*u) % ell for b in range(1,ell) for u in range(ell)}
        if ell >= 5:
            assert set(range(ell))-vals == ({3} if ell == 7 else set())
        for x in range(1,ell+1):
            if gcd(x,21) != 1:
                continue
            if ell == 3:
                for r in range(3):
                    b = (r+1) % 3
                    assert (b**3+3*b*b-x**4-r) % 3 == 0 and 4*x**4 % 3
            else:
                bases = [1] if ell != 7 else [1, 2]
                got = {(v-(x*p)**4) % ell for p in bases for v in vals}
                assert len(got) == ell
    print("Local choices checked over every prime field up to 101.")
    count = 0
    for n in range(1, 20001):
        if list(certificates(n)):
            count += 1
    print(count, "distinct successes up to 20000 with x=1. Family only.")
    for p, u, b, x in [(37, 1119, 1, 1), (101, 2777, 3, 1), (23, 10799, 1, 5)]:
        n = b**3 + 3*(b*u)**2 - (x*p)**4
        sol = next(s for s in certificates(n, x) if s["p"] == p and s["b"] == b)
        assert sol["u"] == u
        print(sol)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', nargs='?', type=int)
    parser.add_argument('--x', type=int, default=1)
    args = parser.parse_args()
    if args.n is None:
        check()
    elif min(args.n, args.x) <= 0:
        parser.error('n and x must be positive')
    else:
        print(next(certificates(args.n, args.x), 'No certificate in this restricted family.'))
