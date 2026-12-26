"""Exact identities for the height argument and the cubic construction.
The finite checks do not address analytic estimates or the sieve.
"""
import sympy as S

a, b, x = S.symbols('a b x', positive=True)
f = S.sqrt(x**4-a**3)/a
s = a**3/x**4
assert S.simplify(f.diff(a) + x**2/a**2*(1+s/2)/S.sqrt(1-s)) == 0
assert S.simplify(f.diff(a, 2)-x**2/a**3*(8-16*s-s**2)/(4*(1-s)**S.Rational(3, 2))) == 0
g = S.sqrt(b+x**2/S.sqrt(b))
h = (10*b**S.Rational(3, 2)*x**2-4*b**3+5*x**4)/(16*b**S.Rational(9, 4)*(b**S.Rational(3, 2)+x**2)**S.Rational(3, 2))
assert S.simplify(g.diff(b,2)-h) == 0
v = S.symbols("v", positive=True)
assert S.simplify((v+1/v**2).diff(v) - (v**3-2)/v**3) == 0
assert (v+1/v**2).diff(v, 2) == 6/v**4
print("Derivative identities passed.")

n, l, h, w, t = S.symbols("n l h w t")
P = ((3*h-n*h**3)*l+(1-3*n*h*h)*v)*(l*l+n*v*v)
assert S.expand(P-(2*h*(l-n*h*v)-(n*h*h-1)*(h*l+v))*(l*l+n*v*v)) == 0
assert S.factor(P.subs(n,-1/h**2)-4*h*(l+v/h)**2*(l-v/h)) == 0
for p in S.primerange(2,44):
    for i in range(p):
        vals = set()
        for j in range(p):
            for k in range(p):
                for r in range(p):
                    val = ((3*j-i*j**3)*k+(1-3*i*j**2)*r)*(k*k+i*r*r)
                    vals.add(val % p)
                if len(vals)==p:
                    break
            if len(vals)==p:
                break
        assert len(vals)==p
print("Rotation at the initial point and all seed residues through 43 passed.")

N = n*w**2
D = 1+4*a
L = 48*a**2-24*a-1
C = n*h*h-1
H = 1+n*h*h
Z = D**3*t**3+N*(1-12*a)*t
W = w*(L*t*t-N)
m = 2*h*Z+C*W
z = C*Z-2*n*h*W
assert S.expand((D**2*t**2+N)**3-4096*N*a**3*t**4-Z**2-n*W**2)==0
assert S.expand(z*z+n*m*m-H**2*(Z**2+n*W**2))==0
assert S.Poly(m, t).all_coeffs()==[S.expand(c) for c in (2*h*D**3,C*w*L,2*h*N*(1-12*a),-C*w*N)]
print("Cubic coefficients, surface and rotation passed.")
