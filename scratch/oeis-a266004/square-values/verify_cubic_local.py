"""Symbolic and small finite-field checks for A266004CubicLocal.tex.

These calculations verify polynomial algebra only. The existence arguments
in the accompanying paper use results from arithmetic geometry.
"""
from sympy import Poly, discriminant, expand, symbols

a, b, r, t, n, u, k, v, w = symbols("a b r t n u k v w")
q = a**2+b**2
dot = 3*r**2/2
U = a + (v**2 + w**2 - 3*r)*v
z = b + (v**2 + w**2 - 3*r)*w
Uline = (q*v**3 - 3*r**2*a*v**2 + (9*r**4/4 - 3*r*b**2)*v + a*b**2)
assert (b**2*U.subs(w,(dot-a*v)/b)-Uline).expand() == 0
assert (discriminant(Uline-q*v**3, v).subs(a**2,-b**2)
        - r**2*((9*r**3-12*b**2)**2-192*b**4)/16).expand() == 0
const = expand(8*a**3*U.subs({v:dot/a,w:0})).subs(a**2,r**3-n)
assert expand(const - (-r**6+20*n*r**3+8*n**2)) == 0

x = 3*k*u+1
R = 2*k**2
A = (9*u**2-3)*k**2+6*k*u
B = 2*k**3+k-3*k*u**2-2*u
N = 8*k**6-A**2-B**2
V, W = 1+B*x**2*t, 3*k-A*x**2*t
assert expand(A*V+B*W-3*R**2/2)==0
params = {a:A,b:B,r:R,v:V,w:W}
Y = V**2+W**2-2*R
Z = z.subs(params)
U1 = U.subs(params)
assert expand(U1.subs(t,0)-x**2)==0
assert expand(Y.subs(t,0)-(5*k**2+1))==0
assert expand(Z.subs(t,0)-(11*k**3+4*k-3*k*u**2-2*u))==0
H = v**2+w**2-3*r
assert expand((H+r)**3 - U**2-z**2-(r**3-a**2-b**2)
              +2*H*(a*v+b*w-dot))==0
f = Poly(U1,t,k,u,domain="ZZ").exquo(Poly(x**2,t,k,u,domain="ZZ"))
f5 = Poly(f.as_expr().subs({k:2,u:0}),t,modulus=5)
assert f5 == Poly(1+4*t+3*t**2+4*t**3,t,modulus=5)
assert [int(f5.eval(j))%5 for j in range(5)] == [1,2,3,3,1]
assert f5.is_irreducible
print("All identities and the cubic reduction modulo five verified.")
