"""Exact local and derivative checks for LongShifts.tex.
Python 3 and SymPy, with assertions enabled. These checks do not
verify the analytic estimates or the results cited in the paper.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
import sympy as S


def folds():
    y, x, a, b = S.symbols("y x a b")
    zeta = (2*y**3-x**4)**S.Rational(1, 2)
    phase = a*S.diff(zeta, y)+b*S.diff(zeta, x)
    h = S.hessian(phase, [y, x])
    at = {y: 1, x: 1}
    m = h.subs(at)
    assert m == S.Matrix([[33*a-42*b, -42*a+54*b], [-42*a+54*b, 54*a-72*b]])
    d = h.det()
    d0 = S.expand(d.subs(at))
    assert d0 == 18*(a**2)-108*a*b+108*b**2
    cross = S.expand(m[0, 0]*d.diff(x).subs(at)-m[0, 1]*d.diff(y).subs(at))
    assert S.rem(cross, d0, a) == 6264*a*b**2-7992*b**3
    for sign in (1, -1):
        root = {a:3+sign*S.sqrt(3), b:1}
        assert S.simplify(d0.subs(root)) == 0
        assert S.simplify(cross.subs(root)).is_nonzero
        assert S.simplify(m[0, 0].subs(root)).is_nonzero
    print("Both fold directions, determinant and transverse derivative verified.")


def balances():
    # Let a,b denote the exponents of |j| and m to base Q.
    # All comparisons are affine on a,b >= 0, a+2b <= 1/2.
    for a,b in ((F(0),F(0)),(F(1,2),F(0)),(F(0),F(1,4))):
        by, cx = F(2,3)-b, F(1,2)-b
        h = (b-a-1)/3
        lam = -2*h
        assert by+h >= cx+h >= 0
        target = -F(1,2)+F(2,3)*(a+2*b)
        assert -(by+cx+2*h) == lam-by-cx == target
        assert max(-cx, -5*lam/6, lam/6-by) <= target
    # Ranges for d=Q^b and T=Q^t. J denotes the exponent of J_0.
    for b,t in ((F(0),F(0)),(F(1,8),F(0)),(F(0),F(3,40))):
        j = F(3,16)-F(3,2)*b-F(1,2)*t
        assert j >= 2*t
        assert b+j+2*(b+t) <= F(3,8)
        err = -F(1,4)+2*b+F(5,3)*t+j/3
        assert err == t-j == -F(3,16)+F(3,2)*(b+t)
        assert err+t <= 0
        assert b-F(1,2) <= err
    for alpha in (F(1,12), F(1,2)):
        assert -alpha/13 == (F(13,6)-alpha)/13-F(1,6)
    assert -F(3,16)+F(5,2)*F(1,100) < -F(3,20)
    print("All frequency and endpoint exponent comparisons passed.")


@lru_cache(None)
def densities(m):
    # Exact counts by circular convolution in the residue ring.
    assert m >= 1
    z = Counter((-i*i) % m for i in range(m))
    x = Counter((-i**4) % m for i in range(m))
    y = Counter((i**3) % m for i in range(m))
    zx = Counter()
    for i,ci in z.items():
        for j,cj in x.items():
            zx[(i+j) % m] += ci*cj
    counts = Counter()
    for i,ci in zx.items():
        for j,cj in y.items():
            counts[(i+j) % m] += ci*cj
    assert sum(counts.values()) == m**3
    return tuple(F(counts.get(i,0), m*m) for i in range(m))


def rho(m,n):
    return densities(m)[n % m]


@lru_cache(None)
def divisors(m):
    return [d for d in range(1, m+1) if m%d==0]


def coef(m,n):
    return sum(int(S.mobius(m//l))*rho(l,n) for l in divisors(m))


def expansion():
    checked = 0
    for n in (1,2,5,7,10,21):
        for d in (1,5,7,13,25,35,49,65,91):
            if gcd(d,6*n)>1:
                continue
            for k in (-14,-13,-7,-5,-4,-1,1,2,3,5,7,10,13,14):
                lhs = [rho(abs(k)*d,n+k*a) for a in range(d)]
                rhs = [rho(abs(k),n)*sum(coef(e,n+k*a)
                       for e in divisors(d) if gcd(k,e)==1) for a in range(d)]
                assert lhs == rhs
                assert sum(lhs) == d*rho(abs(k),n)
                checked += d
    print(checked,"signed local density expansions and their class averages passed.")


def fourier():
    # In Z[t]/(t^m-1), compare Fourier transforms after reduction
    # modulo the mth cyclotomic polynomial. No floating point roots.
    t = S.Symbol('t')
    for p,h in ((5,1),(7,1),(13,1),(5,2),(7,2)):
        m = p**h
        phi = S.Poly(S.cyclotomic_poly(m,t),t,domain=S.QQ)

        def poly(coeff):
            return S.Poly.from_list(list(reversed(coeff)),t,domain=S.QQ).rem(phi)

        def mono(c,j):
            w = Counter((c*v**j) % m for v in range(m))
            return poly([w[r] for r in range(m)])

        def root(k):
            w = [0]*m
            w[k % m] = 1
            return poly(w)

        for n in (1,2,3):
            for a,l in ((1,1),(2,3),(p,1)):
                cl = [coef(m,n+a*l*v) if v % p else F(0) for v in range(m)]
                for r in (0,1,p,m-2):
                    w = [F(0)]*m
                    for v,c in enumerate(cl):
                        w[r*v%m] += c
                    value = poly(w)
                    if a%p == 0:
                        base = coef(m,n)
                        want = poly([0]*m) if h>1 else root(0).mul_ground(base*(m-1 if r % p==0 else -1))
                    else:
                        c = (r*pow(a*l,-1,m)) % m
                        want = poly([0]*m)
                        if c%p:
                            want = (root(-n*c)*mono(-c,2)*mono(c,3)*mono(-c,4)).rem(phi).mul_ground(F(1,m*m))
                        if h==1:
                            want -= root(0).mul_ground(coef(m,n))
                    assert value==want
    print("Exact local additive Fourier identities passed, including prime squares.")


def classes():
    # Check that q == a mod d under the nonzero k switch is equivalent
    # to f == n+ka mod |k|d. Include negative k and noncoprime moduli.
    for D in (53,61,144,203):
        for z in range(1,24):
            for d in (2,3,4,5,7,25):
                for k in range(-9,10):
                    if k==0: continue
                    for a in range(d):
                        q,r = divmod(D-z*z,k)
                        assert (r==0 and q%d==a)==((D-z*z-k*a)%(abs(k)*d)==0)
    print("Both signs of the divisor switch passed.")


if __name__=="__main__":
    folds()
    balances()
    expansion()
    fourier()
    classes()
