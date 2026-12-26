"""Exact checks for JointCorrelations.tex. Run with Python 3 and SymPy.

These symbolic identities and finite tests do not certify analytic estimates.
"""
from itertools import product
from math import gcd

import sympy as sp


def check_zero(expr):
    reduced = sp.factor(expr)
    if reduced != 0:
        raise AssertionError(reduced)


def geometry():
    y, x, k = sp.symbols("Y X kappa")
    r = y**3 - x**4
    phase = k/(2*sp.sqrt(r))
    h = sp.hessian(phase, (y, x))
    grad = sp.Matrix([phase.diff(y), phase.diff(x)])
    correction = 1 - 3*(3*y**3/2 - 4*x**4/3)/(2*r)
    base = -k*sp.hessian(r, (y, x))/(4*r**sp.Rational(3, 2))
    check_zero(h.det()/base.det() - correction)
    for entry in h*sp.Matrix([y/2, x/3]) - correction*grad:
        check_zero(entry)
    center = {y: sp.real_root(2, 3), x: 1}
    check_zero(correction.subs(center) + sp.Rational(3, 2))
    check_zero((x/(3*correction)).subs(center) + sp.Rational(2, 9))
    print("Hessian correction and inverse applied to the gradient passed.")


def phases():
    z, s, t, nu, k, l = sp.symbols("Z0 s t nu kappa kappa2")
    u, v, w = sp.symbols("u v w")
    # Inverse substitution in the zero mode, with nu standing for gamma.
    arg = 2*z*u - nu*s*u**2
    check_zero(z**2 - nu*s*arg - (z - nu*s*u)**2)
    check_zero(arg.diff(u) - 2*(z - nu*s*u))

    def L(a, b):
        return b**3/(a - nu*s*b**2)

    root = sp.sqrt(z**2 - nu*s*k)
    V = k/(z + root)
    check_zero(z - root - nu*s*V)
    check_zero(k - 2*V*root - nu*s*V**2)
    check_zero(V.diff(s) - nu*L(k, V))
    # Regular divided difference, including its value on the diagonal.
    avg = (k*(v**2 + v*w + w**2) - nu*s*v**2*w**2)/(
        (k - nu*s*v**2)*(k - nu*s*w**2))
    check_zero((v-w)*avg - L(k, v) + L(k, w))
    check_zero(avg.subs(w, v) - L(k, v).diff(v))
    ds, dt = -t*nu*(L(k, v) - L(l, w)), -v + w
    rhs = t*nu*(k-l)*w**3/((k - nu*s*w**2)*(l - nu*s*w**2))
    check_zero(ds - t*nu*avg*dt - rhs)
    print("Jacobian, phase derivatives and vector field identity passed.")


def arithmetic():
    # Compare k^3 P_k(a,b) and the sum of d^3 K_{k/d}(0,a/d,b/d)
    # as polynomials evaluated at a primitive kth root of unity.
    z = sp.Symbol("z")
    count = 0
    for k in range(1, 15):
        cyclo = sp.cyclotomic_poly(k, z, polys=True)
        for n, (a, b) in product((1, 6, 35), ((0, 0), (1, -1), (0, 4),
                                              (6, -3), (8, 12), (-2, 0))):
            coeff = [0]*k
            for d in sp.divisors(gcd(k, a, b)):
                m = k//d
                units = [c for c in range(m) if gcd(c, m) == 1]
                for r, y, x in product(range(m), repeat=3):
                    f = y**3 - r*r - x**4 - n
                    index = a*y + b*x
                    if d == 1 and f % k == 0:
                        coeff[index % k] += k
                    for c in units:
                        coeff[(d*c*f + index) % k] -= d**3
            poly = sp.Poly.from_list(coeff[::-1], z, domain=sp.ZZ)
            if not poly.rem(cyclo).is_zero:
                raise AssertionError((k, n, a, b))
            count += 1
    print(count, "exact reduced-denominator identities passed.")


def exponents():
    # Variables below denote exponents of Q. Products become sums.
    R = sp.Rational
    B, C, S, T = R(2, 3), R(1, 2), R(17, 12), R(1, 4)
    H = 1 - T
    e, K = sp.symbols("epsilon K")
    lo, hi = (B+T)/2, R(7, 12) - e/2
    check_zero(B+C - R(7, 6))
    check_zero(S-H - R(2, 3))
    check_zero(hi+S-2 + e/2)
    check_zero(2*hi+S-T-2 - (R(1, 3)-e))
    check_zero(lo-T - R(5, 24))
    F, D = K-T, 2*K+S-T-2
    check_zero(D.subs(K, lo) - R(1, 12))
    My, Mx = 2*K-T-B, 2*K-T-C
    block = My+Mx/2-F-K + K-D/2
    check_zero(block - (K-R(5, 8)))
    # The larger endpoint has K > C for 0 < epsilon < 1/24.
    check_zero((block+(K-C)/2).subs(K, hi) + 3*e/4)
    r, v = -R(5, 12)+e, -R(1, 3)+e
    for expr, value in ((S+r, R(61, 60)), (H+v, R(13, 30)),
                        (r+v, -R(43, 60))):
        check_zero(expr.subs(e, R(1, 60)) - value)
    print("Truncation, block exponents and resolution example passed.")


if __name__ == "__main__":
    geometry()
    phases()
    arithmetic()
    exponents()
