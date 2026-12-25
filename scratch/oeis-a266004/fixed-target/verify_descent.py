"""Exact checks for the cubic singularity obstruction. Requires SymPy."""
from math import gcd
import sympy as S

assert __debug__, "Assertions must be enabled"
r, n, a, b, v, t, A, s, h, x = S.symbols("r n a b v t A s h x")
Q = r**3 - n
P = Q*v**3 - 3*r**2*a*v**2 + (9*r**4/4 - 3*r*b**2)*v + a*b**2
D = 16*A**2 + 8*(2-10*t-t**2)*A + t*(t-4)**3
disc = S.discriminant(P, v)
assert S.expand((16*disc-27*b**2*n**4*D.subs({A:a**2/n,t:r**3/n})).subs(b**2,Q-a**2)) == 0
assert S.expand(S.discriminant(D,A)-256*(2*t+1)**3) == 0
T = (s*s-1)/2
U = (s-3)**3*(s+1)/16
V = (s-1)**2*(3+6*s-s*s)/16
assert S.expand(D.subs({t:T,A:U})) == S.expand(T-1-U-V) == 0
assert S.cancel((U/V).subs(s,h+3) * ((h+2)*(12-h**2)/h)**2 - h*(h+4)*(12-h**2)) == 0
X = 12+48/h
assert S.cancel(X*(X**2-24*X-48)-(48/h**2)**2*h*(h+4)*(12-h**2)) == 0
xp = x-24-48/x
assert S.cancel((xp+48+768/xp)/4-(x*x+48)**2/(4*x*(x*x-24*x-48))) == 0
print('Cubic discriminant, both substitutions and descent identities passed.')

def residues(c, k):
    squares = {i*i % 256 for i in range(256)}
    return [d for d in (1,2,3,6) if any(
        (d*i**4+c*i*i*j*j+(k//d)*j**4) % 256 in squares
        for i in range(256) for j in range(256) if gcd(i,j,256) == 1)]

assert residues(-24,-48) == [1]
assert residues(48,768) == [1,3]
assert 36**3 > 2**12*3**2
print('Positive square classes mod 256 are limited to {1} and {1,3}.')
