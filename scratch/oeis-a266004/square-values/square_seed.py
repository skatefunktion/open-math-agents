"""Exact decision for the integral seed criterion in A266004SquarePell.

The search is finite, with no practical running-time bound. A negative
result concerns these seeds only. Use Python 3.9+ with assertions enabled.
"""
from math import isqrt
import argparse


def unit(c):
    """Continued fractions for sqrt(c) with c positive and nonsquare."""
    r = isqrt(c)
    assert 0 < r and r*r < c
    v, d, a = 0, 1, r
    x0, x1, y0, y1 = 0, 1, 1, 0
    while True:
        x0, x1, y0, y1 = x1, a*x1+x0, y1, a*y1+y0
        if x1*x1 == 1 + c*y1*y1:
            return x1, y1
        v = d*a - v
        d = (c-v*v)//d
        a = (r+v)//d


def pairs(n):
    """Enumerate each possible pair once, by monotonicity in c."""
    h = 1
    while 81*h**5 <= n:
        if n % (4*h**3) == 0:
            N = n // (4*h**3)
            left, right = 9*h//2+1, isqrt(N)
            while left <= right:
                c = (left+right)//2
                p = c*c*(2*c-9*h)
                if p < N:
                    left = c+1
                elif p > N:
                    right = c-1
                else:
                    if isqrt(c)**2 != c:
                        yield c, h
                    break
        h += 1


def seeds(n):
    assert n >= 1
    for c, h in pairs(n):
        D = -c*c+6*c*h-6*h*h
        assert D
        # A solution of norm D has a translate alpha in
        # [sqrt(|D|/epsilon), sqrt(|D|*epsilon)), epsilon=A+b sqrt(c).
        # Both conjugates are bounded by sqrt(2*A*|D|).
        A, b = unit(c)
        if D > 0 and isqrt(D)**2 == D:
            yield c, h, A*isqrt(D), b*isqrt(D)
            continue
        for u in range(1, isqrt((2*A*abs(D))//c)+1):
            f = D + c*u*u
            if f >= 0 and isqrt(f)**2 == f:
                yield c, h, isqrt(f), u
                break


def lift(n, seed, M=1, B=0):
    c, h, t, u = seed
    assert M >= 1 and B >= 0 and 0 < n == 4*c*c*h**3*(2*c-9*h)
    assert t*t+c*c+6*h*h == c*u*u+6*c*h
    D = c*(M*u)**2
    V, w = unit(D)
    while True:
        A, b = 1+2*D*w*w, 2*V*w
        S, T = A+M*b*t, A*t+c*M*u*u*b
        Y, Z = T*T+c*c-4*c*h, T*(T*T+c*c-6*c*h)
        x, d = c*u, S*S
        assert (S-1) % M == (d-1) % M == 0
        assert Y**3 == x**4*d**2 + Z**2 + n == (x*S)**4 + Z**2 + n
        if min(S, Y, Z) > B:
            return dict(x=x, s=S, d=d, X=x*S, y=Y, z=Z)
        V, w = A, b


def selfcheck():
    assert list(seeds(1)) == [] and list(seeds(3)) == []
    assert next(seeds(100)) == (5, 1, 2, 1)
    sample = next(seeds(67760))
    assert sample == (22, 1, 48, 11)
    checked = 0
    for n in (100, 432, 6400, 21168, 62720, 67760, 164836, 402688, 409600, 910000):
        for M in (1, 2, 3, 5, 7, 11, 16):
            lift(n, next(seeds(n)), M, 10**70)
            checked += 1
    print(checked, "exact lifts checked, all coordinates and s above 10^70")
    print("n=100, M=1,", lift(100, next(seeds(100))))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='?')
    parser.add_argument('--modulus', type=int, default=1)
    parser.add_argument('--bound', type=int, default=0)
    args = parser.parse_args()
    if args.n is None:
        selfcheck()
    else:
        if args.n < 1 or args.modulus < 1 or args.bound < 0:
            parser.error("need n>0, modulus>0, bound>=0")
        seed = next(seeds(args.n), None)
        if seed is None:
            print("No integral seed of this type. Other solutions remain possible.")
        else:
            print("c h t u =", *seed)
            for key, num in lift(args.n, seed, args.modulus, args.bound).items():
                print(key, "=", num if num.bit_length() < 13500 else hex(num))
