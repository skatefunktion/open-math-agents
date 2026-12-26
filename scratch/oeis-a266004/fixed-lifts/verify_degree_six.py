"""Exact certificates for A266004DegreeSix.tex. Requires SymPy."""
from math import gcd
from sympy import Poly, Rational as Q, cancel, expand, ground_roots, primerange, resultant, symbols

e, f, k, s = symbols("e f k s")


def coefficients(r, b):
    A = 3*r - 4*b
    B = 3*f + 3*r*r - 6*b*b
    C = r**3 + 6*r*f - 4*b**3
    D = 3*f*f + 3*r*r*f - b**4
    E = 3*r*f*f
    assert expand((s*s+r*s+f)**3 - s*s*(s+b)**4
                  - (A*s**5+B*s**4+C*s**3+D*s**2+E*s+f**3)) == 0
    M = A*k+B
    N = 4*A*C - M*M + 4*k*A*M
    F = 8*A*A*D - M*N + 2*k*A*M*M + 2*k*A*N
    G = 64*A**3*E - N*N + 8*k*A*M*N
    return A, M, N, F, G


# The exceptional case b=0, r=1, has no rational f.
_, _, _, F0, G0 = coefficients(1, 0)
R0 = Poly(resultant(F0, G0, k), f)
assert R0.degree() == 10 and not ground_roots(R0)
print("b=0: no rational root", flush=True)
A, M, N, F, G = coefficients(e, 1)
assert Poly(F, f).LC() == 27
R = resultant(F, G, f)
H = Poly(cancel(R / A**8), e, k, domain="ZZ")
assert expand(H.as_expr()*A**8 - R) == 0
assert H.degree(k) == 10 and H.degree(e) == 14
assert expand(Poly(H.as_expr(), k).LC() - 19349176320*A**6) == 0
assert not H.eval(e, Q(4, 3)).is_zero
H3 = Poly(H.eval(e, 3).as_expr(), k, modulus=13)
assert H3.degree() == 10 and H3.is_irreducible
H1 = H.eval(e, 1)
assert H1.eval(Q(1, 3)) == 0 and H1.diff().eval(Q(1, 3)) != 0
print("H is absolutely irreducible", flush=True)
# A simple finite discriminant root at which the leading coefficient is nonzero
# is a branch value. Reduce the discriminant modulo a prime.
D = Poly(H.as_expr(), k).discriminant()
D = Poly(D, e, modulus=311)
simple = next(piece for piece, m in D.sqf_list()[1] if m == 1)
assert simple.degree() == 32 and simple.gcd(Poly(A, e, modulus=311)).degree() == 0
print("32 simple branch values certified modulo 311", flush=True)


def value(coeffs, t, p):
    v = 0
    for a in coeffs:
        v = (v*t+a) % p
    return v


def sieve(bound):
    # Each numerator j in [-bound,bound] is represented by bit j+bound.
    # Exclude j/l only at primes p with p not dividing l and nonzero
    # leading coefficient in k. A rational root is then p-integral.
    nbits = 2*bound+1
    coefs = [[int(a) for a in Poly(c, e).all_coeffs()]
             for c in Poly(H.as_expr(), k).all_coeffs()]
    tables = []
    for p in primerange(7, 280):
        excluded = []
        for j in range(p):
            q = [value(c, j, p) for c in coefs]
            if q[0] and all(value(q, t, p) for t in range(p)):
                excluded.append(j)
        if not excluded:
            continue
        rep = ((1 << (((nbits+p-1)//p)*p))-1)//((1 << p)-1)
        tables.append((p, [0]+[rep*sum(1 << ((j*l+bound) % p) for j in excluded)
                                for l in range(1, p)]))
    for l in range(1, bound+1):
        bits = (1 << nbits)-1
        for p, bad in tables:
            bits &= ~bad[l % p]
            if not bits:
                break
        while bits:
            one = bits & -bits
            bits ^= one
            j = one.bit_length()-1-bound
            if gcd(j, l) == 1 and 3*j != 4*l:
                yield Q(j, l)


valid = []
for r in sieve(8192):
    for t in ground_roots(H.eval(e, r)):
        args = {e: r, k: t}
        for x in ground_roots(F.subs(args), f):
            vals = args.copy()
            vals[f] = x
            if G.subs(vals) == 0:
                n = x**3 + t*N.subs(vals)**2/(64*A.subs(vals)**3)
                valid.append((r, x, t, n))
print("All surviving (e,f,k,n) with height(e)<=8192:", sorted(valid), flush=True)
assert len(valid) == 5 and all(n <= 0 for _, _, _, n in valid)
