#!/usr/bin/env python3
"""Exact algebra, local finite checks and the example from A266004Seven.tex.
Python 3 and SymPy. Run with assertions enabled. These checks do not
formalize the geometric, local lifting or sieve arguments.
"""
from math import gcd, isqrt, prod
import sympy as S


def eq(lhs, rhs):
    assert S.cancel(lhs-rhs) == 0, (lhs, rhs)


def norm_identity():
    n, u, v, w = S.symbols('n u v w')
    M = S.Matrix([[u,n*w,n*v],[v,u,n*w],[w,v,u]])
    eq(M.det(), u**3+n*v**3+n**2*w**3-3*n*u*v*w)
    r, theta, k = S.symbols('r theta k')
    gamma = theta**2+r*theta-r**2/2
    Q = r**3-n
    eq(S.rem(gamma**2, theta**3-n, theta), r**4/4+2*r*n-Q*theta)
    eq(M.det().subs({u:S.I*k,v:0,w:1}), n**2-S.I*k**3)


def line_identities():
    # Gram entries of the basis w0, delta are 1/Q, A and Q(1+A^2).
    Q, A, L, r, t = S.symbols('Q A L r t')
    n = r**3-Q
    dd = Q*(1+A*A)
    eq(dd/Q-A**2, 1)
    ud = A*(r*r*L-n)/(L-r)+t*(r*L*L-n)*dd/(2*(L-r))
    vv = r**2/Q+2*t*r*L*A+t**2*L**2*dd
    ww = 1/Q+2*t*A+t**2*dd
    uw0 = -vv/2-t*ud
    eq(2*(uw0+t*ud), -vv)
    eq(2*(r*uw0+L*t*ud), -1-n*ww)
    kappa = A*(3*r*r/2+Q/(L-r))
    eq(ud.subs(t,0), -r*r*A/2+kappa)
    eq(uw0.subs(t,0), -r*r/(2*Q))
    H = (L**3-n)*dd/(2*(L-r))
    eq(S.expand(uw0).coeff(t,2), -H)
    eq(S.expand(ud).coeff(t,2), 0)
    p, q, a, b, s = S.symbols('p q a b s')
    D = p*b-q*a
    gram = Q*((a-s*(p-r*a))**2+(b-s*(q-r*b))**2)-1
    eq(S.discriminant(gram,s), 4*Q*((p-r*a)**2+(q-r*b)**2-Q*D**2))
    x, y = S.symbols('x y',real=True)
    delta = x+S.I*y
    eq(S.re((S.I*delta)**3), S.im(delta**3))
    eq(S.im((S.I*delta)**3), -S.re(delta**3))


def point(n,v,w):
    p,q = v
    r,s = w
    D = S.Rational(2)*(p*s-q*r)
    u = S.cancel((q*(p*p+q*q)-s*(1+n*(r*r+s*s)))/D)
    z = S.cancel((r*(1+n*(r*r+s*s))-p*(p*p+q*q))/D)
    Y = S.expand(u*u+z*z+2*n*(p*r+q*s))
    a,b,c = u+S.I*z, p+S.I*q, r+S.I*s
    P,Z = S.expand(a**3+n*b**3+n*n*c**3-3*n*a*b*c).as_real_imag()
    eq(Y**3, n+P*P+Z*Z)
    return Y,P,Z


def two():
    for a,j,target in [(2,-3,1),(10,-1,7),(18,-1,1),(26,-3,7)]:
        for k in range(4):
            n = a+32*k
            Y,P,Z = point(n,(1,0),(S.Rational(j,2),S.Rational(1,2)))
            assert all(v.is_Integer for v in (Y,P,Z))
            assert P % 8 == target
            Q = 27-n
            assert (((2-3*j)**2+9)*pow(Q,-1,8)-1) % 8 == 1
            assert (2*j-3*j*j-3) % 4 == 0
    # Arithmetic mod 4 in Z_2[pi], pi^3=2, for the cubic norm test.
    for b in (0,2):
        for c in range(4):
            B,C = c%2,c//2
            E = (b//2-B-C)%2
            assert (B+2*C-c)%4 == 0 and (2*(B+C+E)-b)%4 == 0


def check_odd():
    # Finite regression tests, in addition to the character-sum proof.
    for p in S.primerange(5,128):
        qr = {x*x % p for x in range(1,p)}
        assert any((12*k*k-1)*pow(8,-1,p)%p in qr for k in range(p))
        representatives = [None]*p
        for a in range(p):
            for b in range(p):
                Q = (a*a+b*b)%p
                if not Q or representatives[Q] is not None:
                    continue
                A = (a**3-3*a*b*b)*pow(Q,-1,p)%p
                B = (3*a*a*b-b**3)*pow(Q,-3,p)%p
                if p>13 and p%3==2 and A*B==0:
                    continue
                if any((A+B*k**3)%p in qr for k in range(p)):
                    representatives[Q]=(A,B)
        assert all(representatives[1:])
        if p>13 and p%3==2:
            for A,B in representatives[1:]:
                assert any((A+B*k**3)%p==0 and 3*B*k*k%p for k in range(1,p))


def seed_fiber():
    R,S0,c1,c2,c3,C,m = S.symbols('R S c1 c2 c3 C m')
    a = [R,S0,S.Integer(1)]
    b = [c1/R,c2/S0,c3]
    cyc = sum(a[j]*b[(j+1)%3]-a[(j+1)%3]*b[j] for j in range(3))
    poly = c2*R**2-c1*S0**2+c3*R*S0**2-c2*R+c1*S0-c3*R**2*S0-C*R*S0
    eq(R*S0*(cyc-C),poly)
    eq(poly.subs({R:0,S0:1}),0)
    eq(poly.diff(S0).subs({R:0,S0:1}),-c1)
    eq(S.expand(poly.subs(R,S0+1)).coeff(S0,2),c2-c1-c3-C)


def order_check(p,fac,g):
    # Every proper prime divisor would have to support order p-1.
    assert prod(q**k for q,k in fac.items())==p-1
    assert pow(g,p-1,p)==1
    assert all(gcd(pow(g,(p-1)//q,p)-1,p)==1 for q in fac)


def example():
    t = S.symbols('t',real=True)
    r,L,Q,n = 3,28,25,2
    F,delta = (-3,-4),(19,17)
    v = tuple(S.Rational(r*a,Q)+L*t*b for a,b in zip(F,delta))
    w = tuple(S.Rational(a,Q)+t*b for a,b in zip(F,delta))
    Y,P,Z = point(n,v,w)
    assert [S.degree(g,t) for g in (Y,P,Z)] == [4,6,6]
    h = S.Rational(L**3-n,2*(L-r))*sum(b*b for b in delta)
    C = (delta[0]+S.I*delta[1])**3
    eq(P.coeff(t,6),h**3*S.im(C))
    eq(Z.coeff(t,6),-h**3*S.re(C))
    y,d,z = 48571630250283,2279523406229516143,196245738211972917624
    x = 11
    assert tuple(g.subs(t,S.Rational(49,50)) for g in (Y,P,Z))==(y,d*x*x,z)
    assert y**3==n+z*z+x**4*d*d and d%18==1 and gcd(d,n*x)==1
    for q in [2,3,11,617,61987,8361623]:
        assert all(q%j for j in range(2,isqrt(q)+1))
    q = 2043012070837
    order_check(q,{2:2,3:2,11:1,617:1,8361623:1},2)
    order_check(d,{2:1,3:2,61987:1,q:1},3)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    for test in (norm_identity,line_identities,two,check_odd,seed_fiber,example):
        test()
        print(test.__name__, 'passed')
