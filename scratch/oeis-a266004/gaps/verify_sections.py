"""Exact coefficient and resultant checks for Sections345.tex. Requires SymPy."""
import sympy as S

a, b, t, h, f, e = S.symbols('a b t h f e')
X = t**3 + a*t + b

def constraints(Y, degree, next_term=None):
    q = S.Poly(Y**3-X**4, t)
    z = [S.Integer(0)]*degree + [S.Integer(1)]
    start = degree-1
    if next_term is not None:
        z[start] = next_term
        start -= 1
    for i in range(start, -1, -1):
        z[i] = S.expand((q.nth(degree+i)-sum(
            z[k]*z[degree+i-k] for k in range(i+1, degree)))/2)
    Z = sum(c*t**i for i, c in enumerate(z))
    R = S.Poly(q.as_expr()-Z**2, t)
    assert R.degree() < degree
    return z, R

Y = t**4 + 4*a*t**2/3 + 4*b*t/3 + S.Rational(1, 3) + 2*a**2/9
Z, R = constraints(Y, 4)
F = S.cancel(R.nth(3)/b).subs(b**2, h)
G = R.nth(2).subs(b**2, h)
assert not F.has(b) and not G.has(b)
P = (2912*a**18 + 37296*a**16 - 32760*a**14 - 1337850*a**12
     - 6569667*a**10 - 16951761*a**8 - 26157006*a**6
     - 23540868*a**4 - 10648503*a**2 - 1476225)
assert S.expand(S.resultant(F, G, h) - 32*a*(2*a**2+3)**2 *
                (2*a**6+7*a**4+28*a**2+27)*P/22876792454961) == 0
assert S.gcd(F.subs(a, 0), G.subs(a, 0)) == h
Q = 4*a**6-27*a**4-162*a**2-243
assert S.expand(G.subs(h, 0)-2*a**3*Q/19683) == 0
for polynomial, p in [(P, 11), (Q, 5)]:
    assert S.LC(polynomial, a) % p
    assert all(polynomial.subs(a, i) % p for i in range(p))
assert R.as_expr().subs({a:0, b:0}) == S.Rational(1,108)
assert [i.subs({a:0, b:0}) for i in Z] == [S.Rational(1,6),0,0,0,1]
print("Quartic residual, resultant and rational-root certificates verified.")

c, d = (4*a+1)/3, (4*b+2*f)/3
Z, R = constraints(t**4+c*t**2+d*t+e, 5, f)
u = (3*e+3*c*c-6*a*a-f*f)/2
v = (6*c*d-12*a*b-2*f*u)/2
w = (6*c*e+3*d*d+c**3-4*a**3-6*b*b-2*f*v-u*u)/2
j = (6*d*e+3*c*c*d-12*a*a*b-2*f*w-2*u*v)/2
for left,right in zip(Z, [j,w,v,u,f,1]):
    assert S.expand(left-right) == 0
for i, value in enumerate([
        3*c*e*e+3*d*d*e-6*a*a*b*b-2*v*j-w*w,
        6*c*d*e+d**3-4*a**3*b-4*b**3-2*u*j-2*v*w,
        3*e**2+3*c*c*e+3*c*d*d-a**4-12*a*b*b-2*f*j-2*u*w-v*v]):
    assert S.expand(R.nth(2+i)-value) == 0
assert S.degree(R.nth(4), b) == 2
Q = S.Poly((Y-S.Rational(1,3))**3-X**4, t)
assert Q.nth(7) == -4*a*b/3
assert Q.nth(6).subs(a, 0) == -2*b*b/3
assert S.expand((4*Q.nth(6)*Q.nth(2)-Q.nth(4)**2).subs(b,0)) == 13*a**8/2187
print("Quintic coefficient formulas and reduced equations verified.")
