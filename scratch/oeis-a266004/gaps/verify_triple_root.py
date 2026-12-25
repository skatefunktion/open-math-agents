"""Check the polynomial substitutions in A266004TripleRoot.md."""
import sympy as S
q,A,B,C,D,t,b,c,e,f,v,W,m,n,h,r,y,N,a,d,k,F,G,X,T,w,z,U=symbols=S.symbols('q A B C D t b c e f v W m n h r y N a d k F G X T w z U')
def check(expr):
    assert S.cancel(expr)==0, S.factor(expr)
# Coefficient comparison in the rotated frame
Q=q**3+C*q+D
R=c*q**2+e*q+f
p=(q*q+b)**3-Q**2-R**2-A**3*N
check(p-((3*b-2*C-c*c)*q**4+(-2*D-2*c*e)*q**3+(3*b*b-C*C-e*e-2*c*f)*q*q-2*(C*D+e*f)*q+b**3-D**2-f*f-A**3*N))
check(3*b*b-C*C-2*(3*b-2*C)*C-3*(b-C)**2)
C0=(c*c-3*v)
b0=(c*c-2*v)
s0=3*v*v/(2*c)
f0=s0+c*C0
check(b0**3-f0**2-v**3+s0**2)
# Tangency at root
d=v**3-N
k=3*v*v/2
eqr=d*(y+2*v)-k*k
check(2*eqr+d*(y-v)+k*(y-v)**2-S.Rational(3,2)*(v**2*y**2-2*N*(y+v)))
n0=v**2*y**2/(2*(y+v))
z2=y**3-n0
check(z2-y**2*(2*y**2+2*y*v-v**2)/(2*(y+v)))
check(eqr.subs(N,n0)-v**2*(v-y)/(2*y**2)*z2)
T2=4*z2/(y**2*w**2)
check(T2.subs(v,y+2*w*w).subs(y,X*w*w)-(3*X**2-4)/(X+1))
a=3*(X+1)
check(a*a*(3*X**2-4)/(X+1)-a*(a*a-6*a-3))
# Denominator descent identity
d=S.symbols('d')
ap=(2*c*c+3*d*d+2*m)/d**2
check(ap**2-(6+4*c*c/d**2)*ap-3-4*(m*m-c**4-3*c*c*d*d-3*d**4)/d**4)
# local restrictions used by descent
assert all((i**4-6*i*i*j*j-3*j**4)%16 not in {0,1,4,9}
           for i in range(16) for j in range(1,16,2))
assert all((i**4-6*i*i*j*j-3*j**4)%9 not in {0,1,4,7}
           for i in range(0,9,3) for j in range(9) if j%3)
assert all((3*i**4-6*i*i*j*j-j**4)%9 not in {0,1,4,7}
           for i in range(9) for j in range(9) if i%3 or j%3)
print('Normalization, tangency, descent and local restrictions checked')

# Polynomial corollary. Symbols here are independent of the earlier conventions.
t,a,b,c,e,f,q,r,s,h,v = S.symbols('t a b c e f q r s h v')
x = t**3+e*t+f
y = t**4+a*t**2+b*t+c
z = t**4+q*t**3+r*t**2+s*t+h
E = S.expand(y**3-x**4-z**2)
values = {}
for degree, unknown in zip(range(10,3,-1), [e,f,c,q,r,s,h], strict=True):
    equation = S.expand(E.coeff(t,degree).subs(values,simultaneous=True))
    slope = equation.coeff(unknown)
    assert slope.is_Rational and slope != 0
    assert equation.as_poly(unknown).degree() == 1
    values[unknown] = S.expand(-equation.subs(unknown,0)/slope)
    check(equation.subs(unknown, values[unknown]))
assert values[e] == 3*a/4 and values[f] == 3*b/4
polys = []
for i in (1,2,3):
    coefficient = S.expand(E.coeff(t,i).subs(values,simultaneous=True))
    normalized = S.cancel(coefficient / (b if i % 2 else 1))
    poly = S.Poly(S.expand(normalized).subs(b**2,v),a,v,domain=S.QQ)
    check(poly.as_expr().subs(v,b**2) - normalized)
    polys.append(poly.as_expr())
r13 = S.Poly(S.resultant(polys[0],polys[2],v),a,domain=S.QQ)
r23 = S.Poly(S.resultant(polys[1],polys[2],v),a,domain=S.QQ)
common = a*(3*a**2+8)**2*(81*a**6+504*a**4+3584*a**2+6144)
assert S.gcd(r13,r23).monic() == S.Poly(common,a,domain=S.QQ).monic()
factor = S.cancel(polys[2].subs(a,0)/v)
assert factor.is_Rational and factor != 0
small = S.expand((y**3-x**4).subs({e:3*a/4,f:3*b/4,c:a**2/8}))
check(small.coeff(t,8))
check(small.coeff(t,7)+3*a*b/4)
small = small.subs(b,0)
check(small-a**6/512-3*a**5*t**2/64-27*a**4*t**4/256-a**3*t**6/16)
check(small.coeff(t,4)**2-4*small.coeff(t,2)*small.coeff(t,6)+39*a**8/65536)
print('Quartic and lower cases checked, common resultant factor',S.factor(common))
