#!/usr/bin/env python3
"""Exact checks for A266004Parabola.tex using Python 3 and SymPy.

Run with assertions enabled. The paper supplies the general arguments
for the degree bounds, integrality and infinite descent.
"""
from math import gcd, isqrt
import sympy as S


def eq(lhs, rhs=0):
    difference = S.cancel(lhs - rhs)
    assert difference == 0, difference


def constant_case():
    t, b, k, u, v, w = S.symbols("t b k u v w")
    r = 2*u/b**4
    eq((r*r*t*t+b**4)**3-(r**3*t**3+3*u*t)**2-b**12, 3*u*u*t*t)
    residual = S.Poly((t*t+k)**3-(t**3+v*t+w)**2, t)
    eq(residual.nth(4), 3*k-2*v)
    eq(residual.nth(3), -2*w)
    eq(residual.as_expr().subs({v:3*k/2,w:0}), 3*k*k*t*t/4+k**3)
    Y, Z = S.Function("Y")(t), S.Function("Z")(t)
    f = Y**3-Z**2
    eq(Z*(3*Y.diff(t)*Z-2*Y*Z.diff(t)), Y*f.diff(t)-3*Y.diff(t)*f)


def linear_case():
    t,k,d,q,K,m,h,rho,e,beta = S.symbols("t k d q K m h rho e beta")
    eq((rho**2*(rho*t+d)**4 + beta*(rho*t+e)**2)/rho**6,
       (t+d/rho)**4 + beta*(t+e/rho)**2/rho**4)
    c, a, b = S.symbols("c a b")
    f = S.Poly((t*t+k)**3-(t**3+c*t**2+a*t+b)**2-(t+d)**4,t)
    eq(f.nth(5), -2*c)
    eq(f.nth(4).subs(c,0), 3*k-2*a-1)
    eq(f.nth(3).subs(c,0), -2*b-4*d)
    ell = (3*k-1)/2
    f = S.Poly(f.as_expr().subs({c:0,a:ell,b:-2*d}),t)
    assert f.degree()==2
    A,B,C = [f.nth(i) for i in (2,1,0)]
    eq(A,3*k*k-ell**2-6*d*d)
    eq(B,4*d*(ell-d*d))
    eq(C,k**3-4*d*d-d**4)
    D = S.expand(B**2-4*A*C).subs(d**2,q)
    assert not D.has(d)
    eq(D.subs(k,-3), -8*(q-3)**3)
    G = S.cancel(D.subs({k:K-3,q:3+K*m})/K**3)
    L = 3*(13+8*m+m*m)
    eq(G, -3*K*K+L*K-(5+2*m)**3)
    eq(G.subs(m,-1), -3*(K-3)**2)
    eq(A.subs({d:0,k:0}),-S.Rational(1,4))
    disc = S.discriminant(G,K)
    eq(disc,3*(m+1)**3*(3*m+7))
    eq((6*K-L)**2+12*G,disc)
    M = (21-h*h)/(h*h-9)
    eq(disc.subs(m,M),h*h*(M+1)**4)
    K0 = 3*(h-1)**3/((h-3)**2*(h+3))
    eq(6*K0-L.subs(m,M), h*(M+1)**2)
    q0 = -24*(h*h-18*h+33)/((h-3)**3*(h+3)**2)
    eq(3+M*K0,q0)
    s2 = q0*(h-3)**4*(h+3)**2/4
    eq(s2, -6*(h-3)*(h*h-18*h+33))
    x = -3*(h-3)/2
    eq(9*s2/16, x**3+18*x**2-27*x)


def higher_degrees():
    T,Q,R,P,a,b,w,v,s = S.symbols("T Q R P a b w v s")
    z = Q**3+3*Q*R/2+3*P/8
    f = 3*Q**2*(R**2-Q*P)/4+R**3-9*Q*R*P/8-9*P**2/64
    eq((Q**2+R)**3-z*z,f)
    Q2,R2 = T**2+a,v*T+w
    eq(S.div(R2**2,Q2,T)[0],v*v)
    f2 = S.Poly(f.subs({Q:Q2,R:R2,P:v*v}), T)
    eq(f2.nth(5),3*v*w/2)
    eq(f2.nth(4).subs(v,0),3*w*w/4)
    eq(f2.nth(2).subs(w,0),-3*a*a*v*v/2)
    Q3,R3 = T**3+a*T+b,w*T**2+v*T+s
    P3,D3 = S.div(R3**2,Q3,T)
    eq(P3,w*w*T+2*w*v)
    f3 = S.Poly(f.subs({Q:Q3,R:R3,P:P3}),T)
    D3 = S.Poly(D3,T)
    eq(D3.nth(2),v*v+2*s*w-a*w*w)
    eq(D3.nth(1),2*v*s-2*a*w*v-b*w*w)
    eq(f3.nth(8),3*D3.nth(2)/4)
    eq(f3.nth(7),3*D3.nth(1)/4)
    g = S.Poly(3*Q3**2*D3.nth(0)/4+R3**3-9*Q3*R3*P3/8-9*P3**2/64,T)
    eq(g.nth(5),-3*w*w*v/8)
    even = f3.as_expr().subs({v:0,b:0})
    eq(even, even.subs(T,-T))
    eq(even.subs(T,0),s**3)
    eq(even.subs({s:0,a:0}),-w**3*T**6/8-9*w**4*T**2/64)


def descent():
    x,X,z,A,B,U,V,d,a,b = S.symbols("x X z A B U V d a b")
    def cubic(t):
        return t*(t*t+a*t+b)
    eq(cubic(b/z), (b/z**2)**2*cubic(z))
    eq(cubic(d*U**2/V**2)*(V**3/(d*U))**2, d*U**4+a*U**2*V**2+b*V**4/d)
    eq(S.discriminant(X**2-(36+4*x)*X+432,X),16*(x*x+18*x-27))
    eq(S.discriminant(z**2+(18-X)*z-27,z),X**2-36*X+432)
    X0 = z+18-27/z
    x0 = (X0-36+432/X0)/4
    eq(x0, (z**2+27)**2/(4*z*(z*z+18*z-27)))
    eq(x0.subs(z,A/B), (A*A+27*B*B)**2/(4*A*B*(A*A+18*A*B-27*B*B)))
    eq((A*A+18*A*B-27*B*B)-(A*A+27*B*B),18*B*(A-3*B))
    eq((A*A+27*B*B).subs(A,3*B),36*B*B)


def local_and_height():
    # d=-1 on E. If U is a unit mod 3, the residue is 2.
    for U in range(81):
        for V in range(81):
            if U%3==V%3==0:
                continue
            W = -U**4+18*U**2*V**2+27*V**4
            if U%3:
                assert W%3==2
            else:
                assert W%81==27
            assert (U*U+27*V*V)%81 != 0
    # d=2 on E' and the 2-adic gcd bound.
    for U in range(16):
        for V in range(16):
            if U%2==V%2==0:
                continue
            W = 2*U**4-36*U**2*V**2+216*V**4
            if U%2:
                assert W%4==2
            else:
                assert W%16==8
            assert (U*U+27*V*V)%8 != 0
    assert 22**3 <= 2**4*3**6 == 11664 < 23**3
    entries = [a*a for a in range(1,isqrt(22)+1)]
    pairs = [(A,B) for A in entries for B in entries if gcd(A,B)==1]
    assert len(pairs)==11
    values = sorted(A*A+18*A*B-27*B*B for A,B in pairs)
    positive = [v for v in values if v>=0]
    assert positive==[61,216,297,517,661]
    assert all(isqrt(v)**2!=v for v in positive)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    for test in (constant_case,linear_case,higher_degrees,descent,local_and_height):
        test()
        print(test.__name__,"passed")
