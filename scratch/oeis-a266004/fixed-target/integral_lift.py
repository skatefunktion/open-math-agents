"""Construct a solution of y^3 = f^2 + g^2 + n with f = R mod 385^k.

This executable mirrors the Lean construction and reads the finite table
directly from A266004ResidueData.lean. It requires only Python 3.9 or later.
"""
from argparse import ArgumentParser
from math import prod
from pathlib import Path
import re

BASE = [(1,-1,-1,0,-1,1), (2,-2,0,-1,-1,2), (2,-2,0,0,-1,2),
        (4,-2,-2,0,-1,2), (4,-4,0,-1,-1,4)]
PRIMES = (5,7,11)


def table():
    source = Path(__file__).with_name("A266004ResidueData.lean").read_text(encoding="utf8")
    return {p: list(map(int, re.search(
        rf"def table{p} : List Nat := \[([^\]]+)\]", source).group(1).split(",")))
        for p in PRIMES}


DATA = table()


def raw(n, row, a, b, t):
    h,p,q,r,s,d = row
    p,q = p+a*r,q+a*s
    r,s = r+b*p,s+b*q
    p,q = p+t*r,q+t*s
    assert p*s-q*r == d
    u = q*(p*p+q*q)-s*(h*h+n*(r*r+s*s))
    v = r*(h*h+n*(r*r+s*s))-p*(p*p+q*q)
    P,Q,R,S = (2*d*c for c in (p,q,r,s))
    y = u*u+v*v+2*n*(P*R+Q*S)
    f = (u**3-3*u*v*v+n*(P**3-3*P*Q*Q)+n*n*(R**3-3*R*S*S)
         -3*n*(u*(P*R-Q*S)-v*(P*S+Q*R)))
    g = (3*u*u*v-v**3+n*(3*P*P*Q-Q**3)+n*n*(3*R*R*S-S**3)
         -3*n*(v*(P*R-Q*S)+u*(P*S+Q*R)))
    return y,f,g


def local(n, j, goal, p, k):
    code = DATA[p][(j*p+n%p)*p+goal%p]
    a,b,t = code//10000,code//100%100,code%100

    def f(z):
        return raw(n,BASE[j],a,b,z)[1]

    assert (f(t)-goal)%p == 0
    inv = pow((f(t+p)-f(t))//p, -1, p)
    q = p
    for _ in range(1,k):
        t += q*(((goal-f(t))//q*inv)%p)
        q *= p
        assert (f(t)-goal)%q == 0
    return a,b,t


def crt(residues, moduli):
    product = prod(moduli)
    v = sum(x*(product//m)*pow(product//m,-1,m) for x,m in zip(residues,moduli))
    return (v+product//2)%product-product//2


def prescribe(n, R, k):
    if n < 0 or k < 0:
        raise ValueError("n and k must be nonnegative")
    j = next((i for i in range(3) if n%(2**(i+1))), 3+(n%16)//8)
    row = BASE[j]
    scale = 2*row[0]*row[-1]
    K = max(k,1)
    coords = [(0,0,0)]+[local(n,j,scale**3*R,p,K) for p in PRIMES]
    moduli = [32768]+[p**K for p in PRIMES]
    y,f,g = raw(n,row,*(crt(c,moduli) for c in zip(*coords)))
    assert y%scale**2 == f%scale**3 == g%scale**3 == 0
    y,f,g = y//scale**2,f//scale**3,g//scale**3
    assert y**3 == n+f*f+g*g and (f-R)%385**k == 0
    return y,f,g


def twisted(n, x, u, k, bound):
    if min(n,x)<1 or min(k,bound)<0:
        raise ValueError("positive n and x, nonnegative k and bound required")
    b = 0
    rest = x
    for p in PRIMES:
        e = 0
        while rest % p == 0:
            e += 1
            rest //= p
        b = max(b,e)
    if rest != 1:
        raise ValueError("x can only have prime divisors 5, 7 and 11")
    A = bound**2+bound+abs(u)+2
    y,f,g = prescribe(n, x*x*(u+385**k*A),2*b+k+A+1)
    d = f//(x*x)
    assert f == x*x*d and y**3 == x**4*d**2+g*g+n
    assert min(y,abs(d))>bound and (d-u)%385**k == 0
    return y,abs(g),d


def self_test():
    for p in PRIMES:
        assert len(DATA[p]) == 5*p*p
        for j in range(5):
            for n in range(p):
                for r in range(p):
                    local(n,j,r,p,3)
    print("975 certificates checked through the third prime power.")
    for n in range(128):
        for k in (0,1,2,6):
            prescribe(n,-11*n+3,k)
    for n in (1,2,4,8,16,24,4974,10**100+5):
        for x in (1,5,77,385**2):
            for u in (-3,0,1):
                twisted(n,x,u,4,2)
    print("512 prescriptions and 96 signed twists checked exactly.")
    assert 584**3 == 6161**2+12697**2+4974
    assert 6161 == 61*101 == 1+16*385 and 78**2 < 6161 < 79**2
    assert 20**3 == 5**4+49**2+4974
    print("Both examples at 4974 checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("inputs", nargs="*", type=int, help="n R k")
    args = cli.parse_args()
    if not args.inputs:
        self_test()
    elif len(args.inputs) == 3:
        y,f,g = prescribe(*args.inputs)
        print("y =", y, "\nf =", f, "\ng =", g)
    else:
        cli.error("supply n R k or no arguments for tests")
