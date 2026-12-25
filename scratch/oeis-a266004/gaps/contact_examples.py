"""Exact rational witnesses for the finite prime avoidance part of the paper.

Run python3 contact_examples.py 50 --through 500 --exact to see all numerators
and denominators. The sieve bound on the number of prime factors is an
existence result. This program does not impose or test that bound.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import count
from math import gcd, isqrt, prod
from check_contact import X, Y, Z, K, line

D = 23518
M = 7530804509065488


def valuation(x, p):
    assert x
    x = abs(x)
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e


def scale(n):
    a = valuation(n, 2)
    i = 2 if a < 4 else int(4 < a < 16)
    j, k = int(n % 81 != 0), int(n % 49 != 0)
    h = int(n % 11 not in (1, 3, 4, 5, 9) and n % (11**12) != 0)
    return 2**i * 3**j * 7**k * 11**h


def mod(x, p):
    return (x.numerator * pow(x.denominator, -1, p)) % p


def is_prime(p):
    return p >= 2 and all(p % t for t in range(2, isqrt(p)+1))


def seed(N, through):
    B = 17 * 1069 * (2 if valuation(N,2)==4 else 1) * (11 if N%11 else 1)
    x, y, z = X[0], Y[0], Z[0]
    h, u, w = line(x,y,z,0)
    for q in count(4 * (max(through,1069)//4) + 1,4):
        if q <= max(through,1069) or not is_prime(q):
            continue
        if (h * (x*h+u) * y * w) % q == 0:
            continue
        if N % 11 and (mod(Q(N,M),11)-887*mod(Q(D,B*q),11)**12) % 11:
            continue
        t, v = Q(N * (B*q)**11, K), Q(1, B*q)
        xyz = tuple(sum(f[i]*t**i*v**(len(f)-i-1)
                        for i in range(len(f))) for f in (X,Y,Z))
        if any(mod(p*z,p)==0 for p in (17,1069) for z in xyz[:2]):
            continue
        if any(mod(p**2*xyz[2],p)==0 for p in (17,1069)):
            continue
        assert xyz[1]**3-xyz[0]**4-xyz[2]**2 == N
        return xyz,q


def slopes(N,xyz,through):
    x,y,z = xyz
    yield 0,2
    for p in (17,1069):
        i, c = mod(z/x**2,p), mod(y/x,p)
        assert i*i%p == p-1 and c
        for b in range(p):
            a = c**3
            B = 4*i*i*3*c*c*b-a*a
            r = 8*i**4*3*c*b*b-a*B
            d = B*B-64*i**6*(b**3-N)
            L = d*d+4*a*r*d+8*B*r*r
            if r*L%p:
                yield mod((y-b)/x,p*p),p*p
                break
        else:
            raise AssertionError("no intercept")
    for p in range(5,through+1,4):
        if p not in (17,1069) and is_prime(p):
            local = [mod(coord,p) for coord in xyz]
            c = next(c for c in range(min(p,13)) if line(*local,c)[0]%p)
            yield c,p


def example(n,through):
    assert n>0 and through>=2
    d0 = scale(n)
    N = n * d0**12
    xyz,q = seed(N,through)
    x,y,z = xyz
    c, step = 0, 1
    for residue,p in slopes(N,xyz,through):
        c += step * ((residue-c)*pow(step,-1,p)%p)
        step *= p
    h,u,w = line(x,y,z,c)
    triple = abs(x+u/h), y+c*u/h, abs(w/h**2)
    X1,Y1,Z1 = triple
    assert min(triple)>0 and Y1**3-X1**4-Z1**2 == N
    for coord,power in zip(triple,(3,4,6)):
        assert valuation(coord.denominator,q) == power
        assert all(coord.denominator%p for p in (2,3,7,11,17,1069))
    P = prod(p for p in range(2,through+1) if is_prime(p))
    assert all(gcd(coord.denominator,P)==1 for coord in triple)
    return d0,q,c,triple


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('n',type=int,nargs='?',default=1)
    ap.add_argument('--through',type=int,default=100)
    ap.add_argument('--exact',action='store_true')
    args = ap.parse_args()
    if args.n<1 or args.through<2:
        ap.error("use n >= 1 and through >= 2")
    d0,q,c,triple = example(args.n,args.through)
    print(f"Verified rational point on target {args.n} * {d0}^12.")
    print(f"All denominator primes exceed {args.through}.")
    print(f"The auxiliary prime {q} occurs with exact exponents 3,4,6.")
    if args.exact:
        from decimal import Decimal
        for name,value in zip('xyz',triple):
            print(name,'=',Decimal(value.numerator),'/',Decimal(value.denominator))
