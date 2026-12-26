"""Checks for MixedArcs.tex. Python 3 with SymPy, assertions enabled.
These exact identities and finite tests do not verify the analytic estimates.
"""
from fractions import Fraction as F
from math import gcd, cos, pi, sqrt, exp
import sympy as S


def derivatives():
    x, y, t = S.symbols("x y t")
    coords = (x, y)
    f = S.sqrt(2*y**3 - x**4)
    origin = {x: 1, y: 1}
    def base(z):
        return z.subs(origin)
    def grad(z):
        return S.Matrix([z.diff(i) for i in coords])

    # The exceptional directions are the roots of t^2 - 6t + 6.
    g = f.diff(x) + t*f.diff(y)
    h = S.hessian(g, coords)
    determinant = S.factor(h.det())
    q = t*t - 6*t + 6
    assert S.expand(base(determinant) - 18*q) == 0
    assert S.resultant(base(h[1, 1]), q, t) != 0
    curvature = base(h[1, 1]*determinant.diff(x) -
                     h[1, 0]*determinant.diff(y))
    assert S.rem(curvature, q, t) == 6264*t - 7992
    assert S.resultant(6264*t - 7992, q, t) != 0

    # The two derivatives of the critical value, at fixed dual frequency.
    g = f.diff(y)
    h = base(S.hessian(g, coords))
    assert h == S.Matrix([[54, -42], [-42, 33]])
    nu = base(grad(g))
    assert nu == S.Matrix([6, -3])
    b = -h.inv()*nu
    assert b == S.Matrix([-4, -5])
    dg = g
    for _ in range(3):
        dg = (grad(dg).T*b)[0]
    assert base(dg) == -45
    assert 3*(b.T*h*b)[0] + base(dg) == -18
    j = g.diff(y, 2)
    assert base(j) == 33 and base(grad(j)) == S.Matrix([498, -423])
    assert (3*base(j)+(b.T*base(grad(j)))[0])/12 == S.Rational(37, 2)

    # Independently recover the value derivatives by a linear displacement
    # in rho. Stationarity and its first variation remove higher displacements.
    r, s = S.symbols("r s")
    pos = {x: 1-4*r, y: 1-5*r}
    v = (1+r)*g.subs(pos) + s**2*(1+r)**3*j.subs(pos)/24
    assert S.diff(v, r, 3).subs({s: 0, r: 0}) == -18
    assert S.diff(v, s, 2, r).subs({s: 0, r: 0}) == S.Rational(37, 2)
    print("Both fold directions and mixed critical derivatives passed.")


def arithmetic():
    count = 0
    for q in range(1, 55):
        units = [a for a in range(q) if gcd(a, q) == 1]
        c = [round(sum(cos(2*pi*a*d/q) for a in units)) for d in range(q)]
        divs = [d for d in range(1, q+1) if q % d == 0]
        for j in (0, 1, 2, 5, 12, 30):
            for d0 in range(q):
                actual = sum(c[(d0-r*r) % q]*cos(2*pi*j*r/q)
                             for r in range(q))/q
                pred = sum(int(S.mobius(q//d)) *
                           sum(cos(2*pi*j*r/q) for r in range(d)
                               if (d0-r*r) % d == 0)
                           for d in divs if j % (q//d) == 0)
                assert abs(actual-pred) < 1e-9
                count += 1
    print(count, "Ramanujan and quadratic-root identities passed.")


def exponents():
    # Each summand of the joint second derivative bound.
    B, M, k, p, u = S.symbols('B M k p u', positive=True)
    D, J, lam = k*p/B, B*u, M*u
    assert S.simplify((1+D*lam**2/M)*(1+D/J)/(D*lam) -
                      (B/(k*p*M*u)+k*p/B**2+u+1/(B*M*u**2))) == 0
    # Check the exponents at the vertices where a bound on K changes.
    for j in (F(0), F(1, 18), F(3, 16)):
        m_switch = F(1, 6)+j/6
        for m in (F(0), 2*j/3, m_switch, F(13, 48)):
            K = max(0, min(F(1, 6)-j/2, m-2*j/3))
            r = K/4
            assert m-(1+j)/3+r <= -F(1, 48)
            assert F(1, 2)-(1+j)/3 >= F(5, 48)
            if not K:
                continue
            for k in (F(0), K):
                for u in (-(1+j)/3, -(1+j)/3+r):
                    for term in (F(2, 3)-k-(1+j)-m-u, k+j-F(1, 3),
                                 u, -F(2, 3)-m-2*u):
                        assert term <= -K
    assert F(1, 4)+F(1, 48) == F(13, 48)
    assert 1+F(1, 3)+F(1, 16) == F(67, 48)
    assert 1+F(1, 3)+F(1, 12) == F(17, 12)
    assert F(4, 15)+F(67, 48*500)-F(13, 48) == -F(11, 8000)
    assert F(7*4, 8*15)+F(17, 12*500)-F(1, 4) < -F(11, 8000)
    print("Derivative scales, exponent endpoints and example passed.")


if __name__ == "__main__":
    derivatives()
    arithmetic()
    exponents()
