"""Exact polynomial checks for A266004Conic.tex. Python 3 + SymPy."""
import sympy as S


def eq(p, q=0):
    if S.cancel(S.expand(p-q)) != 0:
        raise ArithmeticError(S.factor(p-q))


def constant_case():
    d, L, s, h = S.symbols("d L s h")
    W = 2*s*d-3*L**2
    P = (d+L)**3+3*(d+L)*W-(3*d/2+3*L+s)**2-d**2*W
    eq(S.Poly(S.expand(P.subs(s,S.Rational(1,2))),d).nth(2), 3*(L+S.Rational(1,2))**2)
    P = S.cancel(P.subs(d,(3*L**2+3*L+h)/(2*s-1)))
    A,B,C,D,E = S.Poly(P,L).all_coeffs()
    delta = 8*s-1-4*h
    eq(A, 9*delta/(4*(2*s-1)**2))
    U = C-3*B**2/(8*A)
    V = D-B*C/(2*A)+B**3/(8*A**2)
    eq(-72*(2*s-1)**2*delta*U+S.Rational(81,2)*delta**2*V,13*(2*s-1)**4)
    print("Constant radical coefficient verified.")


def linear_case():
    t,r,a1,s,k,h,c0,c1,D1,m = S.symbols("t r a1 s k h c0 c1 D1 m")
    a = (1+r)*t**2+a1*t+k
    c = (1+3*r)*t**2+c1*t+c0
    d = (3+r)*t**2/2+D1*t+h
    W = 2*c*d-3*a**2
    W3 = S.expand(W).coeff(t,3)
    # Leading terms of W are 4*r*t^4 + 4*s*t^3 before removal of t^2.
    P5 = S.expand(a**3+3*a*t**2*(4*r*t**2+4*s*t)
                  -t**2*c**2-d**2*(4*r*t**2+4*s*t)).coeff(t,5)
    sub = {c1:3*(a1+s)/2,D1:(3*a1-s)/4}
    eq(W3.subs(sub),4*s)
    eq(P5.subs(sub))
    det = S.det(S.Matrix([W3,P5]).jacobian([c1,D1]))
    eq(det,4*(1-r)**3)
    if S.factor(det)==0:
        raise ArithmeticError("singular leading normalization")
    print("Leading coefficient determinant", S.factor(det))
    sub.update({k:2*h*m/3,c0:2*h*m**2/3})
    Q = S.expand(W.subs(sub))
    eq(Q.coeff(t,0))
    print("Coefficient of t",S.factor(Q.coeff(t,1)))
    eq(Q.coeff(t,1),h*(m-3)*((m-1)*3*a1-(m+3)*s)/3)
    rad = S.cancel((Q-Q.coeff(t,1)*t)/t**2)
    a,c,d = (f.subs(sub) for f in [a,c,d])
    R = a**3+3*a*t**2*rad-t**2*c**2-d**2*rad
    coeffs = S.Poly(S.expand(R),t).all_coeffs()
    eq(coeffs[0].subs(m,3),3*(r-1)**2*(s-a1)**2/16)
    L,H,q,w = S.symbols("L H q w")
    par = {m:3-L, r:1+q*L, h:H/L, a1:(6-L)*w, s:3*(2-L)*w}
    A = q**2*(9*w**2-2*H*q)/12
    B = w*((9*q+8)*w**2-2*H*q*(q+1))
    C = (243*w**4+9*H*(4-3*q)*w**2-2*H**2*(3*q**2+6*q+2))/9
    D = 2*H*w*(27*w**2-6*H*q-2*H)/3
    E = H**2*(81*w**2-18*H*q-8*H)/27
    for i,f in enumerate([A,B,C,D,E]):
        eq(coeffs[i].subs(par), f*L**(4-i))
    F,G = 8*A*C-3*B**2,16*A**2*D-B**3
    K = 19773*q**4+37080*q**3+26400*q**2+8448*q+1024
    eq(S.resultant(F,G,H), -S.Rational(32768,531441)*q**12*w**27*
       (3*q**2-24*q-16)*(3*q**2+72*q+32)*K)
    if 19773%7==0 or any(K.subs(q,i)%7==0 for i in range(7)):
        raise ArithmeticError("modulo seven test")
    print("Linear radical coefficient and resultant verified.")


if __name__ == "__main__":
    constant_case()
    linear_case()
