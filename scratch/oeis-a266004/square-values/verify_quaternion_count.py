"""Arithmetic checks for QuaternionCount.tex. Python 3.9+, no packages.

This checks polynomial identities and finite examples. The sieve and
asymptotic estimates have separate proofs in the paper.
"""

from itertools import product
from math import comb, factorial

W = 5**7 * 3 * 7 * 11 * 13 * 17 * 19


def mul(x, y):
    a, b, g, e = x
    A, B, G, E = y
    return (a*A-b*B+3*g*G+3*e*E,
            a*B+b*A+3*e*G-3*g*E,
            a*G+g*A-b*E+e*B,
            a*E+e*A+b*G-g*B)


def bar(q):
    a, b, g, e = q
    return a, -b, -g, -e


def forms(a, b, g, e):
    h = 5*a*a+b*b+6*g*g+18*e*e+19*a*e+5*b*g
    c = (5*a+9*e)**2+6*(b+2*g)**2
    t = 3*a*g-a*b+3*g*e-3*b*e
    L = 5*a*a+9*a*e+3*b*b+3*b*g-6*g*g
    D = -c*c+6*c*h-6*h*h
    return c, h, t, L, D


def check_polynomials():
    # Degree <= 4 in each variable. A five-point grid per variable
    # suffices to prove these identities by polynomial interpolation.
    v = (0, 3, 1, 0)
    for q in product(range(5), repeat=4):
        a, b, g, e = q
        c, h, t, L, D = forms(*q)
        norm = a*a+b*b-3*e*e-3*g*g
        C = 2*h+norm
        A = 2*c-3*C+2*norm
        r = mul((2, 0, 0, 1), q)
        assert mul(q, bar(q)) == mul(r, bar(r)) == (norm, 0, 0, 0)
        assert mul(mul(r, v), bar(r)) == (0, 3*C, A, -2*t)
        assert 2*c-9*h == L and t*t-c*norm == D
        assert (mul(q, v) == mul(v, q)) == (e == 0 and b == 3*g)
    # Degree <= 6 in each variable.
    for T, c, h in product(range(7), repeat=3):
        Y = T*T+c*c-4*c*h
        Z = T*(T*T+c*c-6*c*h)
        X2 = c*(T*T+c*c-6*c*h+6*h*h)
        assert Y**3-Z*Z-X2*X2 == 4*c*c*h**3*(2*c-9*h)
    for lam in range(3):
        assert 4*(25-5*lam)*(81-18*lam)-(90-19*lam)**2 == -lam**2
        assert 4*(6-lam)*(24-6*lam)-(24-5*lam)**2 == -lam**2
    for s, t in ((90, 19), (24, 5)):
        assert s*s-6*s*t+6*t*t == 6
    print("Quaternion, Pell, and quadratic block identities passed.")


def check_generalization():
    # Work with u0^2 r instead of r, so every product is integral.
    v = (0, 3, 1, 0)
    for c0, h0, t0, u0 in ((5, 1, 2, 1), (22, 1, 48, 11)):
        C0 = u0*u0+2*h0
        A0 = 2*c0-u0*u0-6*h0
        B0 = 2*t0
        v0 = (0, 3*C0, A0, B0)
        r = tuple(x+u0*u0*y for x, y in zip(v0, v))
        dr = 12*u0**4 + 2*(9*C0-3*A0)*u0**2
        assert dr > 0 and mul(r, bar(r)) == (dr, 0, 0, 0)
        assert tuple(x*u0**2 for x in mul(r, v)) == mul(v0, r)
        for q in product(range(3), repeat=4):
            w2 = mul(q, bar(q))[0]
            Q = mul((2, 0, 0, -1), mul(q, r))
            assert mul(Q, bar(Q)) == (w2*dr, 0, 0, 0)
            scalar, i, A, B = mul(mul(q, v0), bar(q))
            assert scalar == 0 and i % 3 == 0
            C = i//3
            h2 = C-w2*u0*u0
            c2 = A+3*C-2*w2*u0*u0
            c, h, t, L, D = forms(*Q)
            assert 2*c*u0**2 == dr*c2 and 2*h*u0**2 == dr*h2
            assert 2*t*u0**2 == -dr*B
            assert 4*D*u0**4 == dr**2*(B*B-2*c2*w2*u0*u0)
    print("General seed change of variables passed for n0 = 100 and 67760.")


def cleared(p, b, g, e):
    # Scale (a,b,g,e,u) by 2p to clear denominators.
    u = 3*g*g+3*e*e-b*b-p*p
    c, h, _, L, D = forms(u+2*p*p, 2*p*b, 2*p*g, 2*p*e)
    return u*c*h*L*D


def check_cone(p):
    assert p % 32 == 31
    assert cleared(p, 0, 0, 0) == 5**6*p**22
    values = [cleared(p, 1, 96*p, e) for e in range(23)]
    for _ in range(22):
        values = [y-x for x, y in zip(values, values[1:])]
    assert values == [-5**6*3**11*factorial(22)]
    roots = [[] for _ in range(p)]
    for j in range(p):
        b = 1+32*j
        roots[b*b % p].append(b)
    count = 0
    for j, k in product(range(p), repeat=2):
        g, e = 96*p+32*j, 32*k
        w = 3*g*g+3*e*e
        for b in roots[w % p]:
            u, rem = divmod(w-b*b-p*p, 2*p)
            assert rem == 0 and 13311*p < u < 26112*p
            a = u+p
            c, h, t, L, D = forms(a, b, g, e)
            n = 4*c*c*h**3*L
            F = u*c*h*L*D
            assert u % 32 == 1 and a % 32 == 0
            assert c % 64 == 6 and h % 32 == 1 and L % 32 == 3
            assert n > 0 and n % 512 == 432
            assert t > 0 and t*t-c*u*u == D and F % 8 == 4
            assert cleared(p, b, g, e) == F*(2*p)**11
            count += 1
    assert count == p*p
    assert (2*p)**11 * 5**6 * pow(p*pow(2, -1, W), 11, W) % W == cleared(p, W, 2*W, 3*W) % W
    print("p =", p, "passed for", count, "cone triples.")


def legendre(a, ell):
    m = pow(a, (ell-1)//2, ell)
    return -1 if m == ell-1 else m


def check_density(ell):
    # The proof gives an explicit upper margin: each projective section
    # contributes at most ell^2 + 6 ell + 1, by at most five rank-4 directions.
    count = sum(cleared(1, b, g, e) % ell == 0
                for b, g, e in product(range(ell), repeat=3))
    coeff = 5+legendre(-6, ell)+legendre(3, ell)
    assert count <= coeff*(ell*ell+6*ell+1)+2*(ell+1)
    assert count <= 22*ell*ell
    print("ell =", ell, "density numerator", count, "passed.")


def check_sieve():
    thresholds = (2, 4, 6)
    for hits in product(range(11), repeat=3):
        upper = [sum((-1)**j * comb(t, j) for j in range(k+1))
                 for t, k in zip(hits, thresholds)]
        gap = [comb(t, k+1) for t, k in zip(hits, thresholds)]
        value = upper[0]*upper[1]*upper[2]
        for i in range(3):
            value -= gap[i]*upper[(i+1) % 3]*upper[(i+2) % 3]
        assert value <= int(sum(hits) == 0)
    print("Truncated band sieve inequalities passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_polynomials()
    check_generalization()
    for p in (31, 127, 191):
        check_cone(p)
    for ell in (23, 29, 31, 37, 41, 43, 47):
        check_density(ell)
    check_sieve()
