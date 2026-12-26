"""Exact checks for the cubic-section classification.
Python 3.9+ and SymPy. Keep assertions enabled.
"""
import sympy as S
from itertools import product


def reductions():
    # Direct coefficient comparison in the residue field.
    p = 19
    assert pow(-6, 9, p) == 18 and 13*3%p==1 and 10*2%p==1

    def mul(a,b):
        c = [0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                c[i+j] += u*v
        return [u%p for u in c]

    def list_points(degree):
        H = int(degree == 5)
        out = []
        for a,b,e in product(range(p),repeat=3):
            x = [b,a,0,1]
            x2 = mul(x,x)
            x4 = mul(x2,x2)
            for f in (range(p) if H else [1]):
                y = [e,(4*b+2*H*f)*13%p,(4*a+H*H)*13%p,0,1]
                y3 = mul(mul(y,y),y)
                R = [(v-u)%p for u,v in zip(x4,y3)]
                z = [0]*4+[f,H]
                if any((R[i]-mul(z,z)[i])%p for i in range(degree+4,11)):
                    continue
                for j in range(3,-1,-1):
                    z[j] = 10*(R[j+degree]-mul(z,z)[j+degree])%p
                z2 = mul(z,z)
                if all((R[i]-z2[i])%p == 0 for i in range(1,11)):
                    out.append((a,b,e,*z))
        return out

    assert list_points(5) == []
    assert list_points(4) == [(0,0,13,16,0,0,0,1,0)]
    print("Both reductions at 19 passed.")


def implicit():
    t,a,b,e,H,c,d,g,h = S.symbols("t a b e H c d g h")
    X=t**3+a*t+b
    Y=t**4+(4*a+H**2)*t**2/3+(4*b+2*H)*t/3+e
    Z=H*t**5+t**4+c*t**3+d*t**2+g*t+h
    P=S.Poly(27*(Y**3-X**4-Z**2),t)
    F=S.Matrix([P.nth(i) for i in [8,7,6,5,4,1]])
    V=[e,c,d,g,h,H]
    O=[S.Rational(1,3),0,0,0,S.Rational(1,6),0]
    J=F.jacobian(V).subs(dict(zip(V,O))|{a:0,b:0})
    assert J.det()==1033121304 and J.det()%19!=0
    u=S.symbols('u')
    jet = list(O)

    def val(p):
        return S.Poly(p.xreplace(dict(zip(V,jet))|{a:a*u,b:b*u}),u)

    for i in range(1,4):
        new=J.inv()*S.Matrix([val(p).nth(i) for p in F])
        jet=[S.expand(z-w*u**i) for z,w in zip(jet,new)]
    assert all(val(p).nth(i)==0 for p in F for i in range(4))
    assert [val(P.nth(3)).nth(i) for i in range(4)]==[0,0,6*a*b,-20*b**3]
    assert [val(P.nth(2)).nth(i) for i in range(4)]==[0,0,3*b**2,-2*a**3/3]
    t0=S.symbols('v')
    assert S.expand((t**4+12*t0**2)**3-t**12-(6*t0*t**4+36*t0**3)**2)==432*t0**6
    print("Implicit equations through degree three and exact family passed.")


def no_roots(p,x):
    P=S.Poly(p,x,domain=S.QQ).clear_denoms(convert=True)[1].primitive()[1]
    for q in S.primerange(2,1000):
        if P.LC()%q and all(P.eval(j)%q for j in range(q)):
            return q
    raise ValueError("No modular certificate")


def sextic():
    t,b,L,d,r,s,e,k=S.symbols("t b L d r s e k")
    X=t**3+b*t
    Y=t**4+d*t*t+r*t+e
    F=S.Poly(Y**3-L*X**4,t)
    zs=[S.S(1)]
    for j in range(1,7):
        v=sum(zs[i]*zs[j-i] for i in range(1,j))
        zs.append(S.factor((F.nth(12-j)/(1-L)-v)/2))
    rs=[]
    for i in (5,4,3,2):
        RHS=(1-L)*sum(zs[j]*zs[12-i-j] for j in range(6-i,7))
        R=S.fraction(S.factor((F.nth(i)-RHS)/r**(i%2)))[0]
        A=S.expand(R).subs(r**2,k)
        assert not A.has(r)
        rs.append(A)
    R5,R4,R3,R2=rs
    assert S.expand(S.factor(R5.coeff(e))-(12*(L-1)*(4*L-1)))==0
    assert S.expand(S.factor(R3.coeff(k))-((L-1)*(8*L**2+20*L-1)))==0
    e0=S.cancel(-R5.subs(e,0)/R5.coeff(e))
    k0=S.cancel(-R3.subs({e:e0,k:0})/R3.coeff(k))
    P,Q=[S.fraction(S.factor(z.subs({e:e0,k:k0})))[0] for z in (R4,R2)]
    assert all(S.Poly(f,b,d).is_homogeneous for f in (P,Q))
    assert [S.Poly(f,b,d).total_degree() for f in (P,Q)]==[4,5]
    assert S.expand(S.factor(S.gcd(P.subs(b,0),Q.subs(b,0)))-(12*L*d**4))==0
    assert S.cancel(k0.subs({b:0,d:0}))==0
    Res=S.resultant(P.subs(b,1),Q.subs(b,1),d)
    J=L**11*(L-1)**14*(4*L-1)**4*(8*L**2+20*L-1)**3
    F=S.cancel(Res/J)
    assert S.degree(F,L)==21
    print("Asymmetric degree six certificate prime",no_roots(F,L))
    A,B=[S.primitive(f.subs(k,0))[1] for f in (R4,R2)]
    R=S.factor(S.resultant(A,B,e))
    R0=S.factor(R.subs(b,0))
    R1=S.factor(R.subs(b,1))
    def equal_up_to_scale(U,V):
        T=S.cancel(U/V)
        assert T!=0 and T.is_rational
    C=L**2*(L-1)**6
    W=64*L**3-48*L**2+228*L-1
    equal_up_to_scale(R0,C*d**10*(4*L-1)*(8*L+1)*W)
    print("Zero linear coefficient certificate prime",no_roots(W,L))
    P,Q=sorted((p for p,k0 in S.factor_list(R1)[1] if S.degree(p,d)>=4),key=lambda p:S.degree(p,d))
    equal_up_to_scale(R1,C*P*Q)
    assert S.expand(S.Poly(P,L).LC()-(16*(d-1)**2))==0
    assert P.coeff(L,1)==72*d**4-384*d**3+760*d**2-672*d+224
    assert S.expand(S.factor(S.discriminant(P,L))-(192*(d-2)**2*(d-1)**2*(3*d-4)**2*(3*d**2-6*d+4)))==0
    D=27*d**6-216*d**5+702*d**4-1180*d**3+1071*d**2-486*d+81
    equal_up_to_scale(S.discriminant(Q,L),(d-2)**6*(d-1)**12*(3*d-4)**12*D)
    print("Sextic discriminant and exceptional d=0 certificate primes",
          no_roots(D,d),no_roots(4*L**3-3*L**2+18*L-3,L))
    for x0,w0 in [(0,L*(4*L**3-3*L**2+18*L-3)),(1,1),(2,L**2),
                  (S.Rational(4,3),(L-1)**3*(4*L-1))]:
        equal_up_to_scale(Q.subs(d,x0),w0)
    for x0,w0 in [(0,L**2+14*L+1),(1,1),(2,L**2),(S.Rational(4,3),(L-1)**2)]:
        equal_up_to_scale(P.subs(d,x0),w0)
    D0=1+(s-3/s)/6
    V0=(s+3/s)/2
    L0=S.factor(((8*(d-2)*(d-1)*(3*d-4)*V0-P.coeff(L,1))/(32*(d-1)**2)).subs(d,D0))
    assert S.cancel(P.subs({d:D0,L:L0}))==0
    assert S.cancel((1-L0)/L0+9*(s-3)*(s+1)**3/((s+3)**2*(s**2-6*s-3)))==0
    x=3*(s+1)/(s-3)
    assert S.cancel((x**3-6*x*x-3*x)-36*(-(s-3)*(s+1)*(s**2-6*s-3))/(s-3)**4)==0
    q=t**2+30*t-1962
    h=2*t**3-153*t**2+7182*t-28242
    u=(t-66)*(t**3+126*t**2-3456*t+100332)
    w=162*(t**3-117*t**2+2376*t-52758)
    assert S.gcd(q,h)==1
    assert S.expand(S.resultant(d*u-w,L*(2187*q**2+h**2)-2187*q**2,t)-2**8*3**84*Q)==0
    print("Both degree-six factors and their parameter identities passed.")


if __name__=="__main__":
    reductions()
    implicit()
    sextic()
