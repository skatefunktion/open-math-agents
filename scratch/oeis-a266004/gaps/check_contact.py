"""Finite checks for A266004Contact.tex. Uses only Python's standard library."""
from fractions import Fraction as Q
from math import gcd, isqrt
from itertools import product

# Coefficients in ascending order of T in X(T,1), Y(T,1), Z(T,1).
X=[241704256196473048,1333585480397148,-15345104413056,159844837636]
Y=[157651125113876222461028,6355834192777553264000,-32052227825917514952,-371822109997955584,2904860234359028]
Z=[-22477424436997266122645473741886744,-4070276608558240730892370935117696,-8720726668509863044939262652984,703703443226724158563719680768,-1760958358185824343908361384,-29657013746713604728232448,154463613264133357959544]
K=7530804509065488*23518**12

def convolution(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, r in enumerate(a):
        for j, s in enumerate(b):
            c[i+j] += r*s
    return c


def power(a, k):
    r = [1]
    for _ in range(k):
        r = convolution(r, a)
    return r


def det(a):
    # Rational Gaussian elimination with exact pivots.
    a = [list(map(Q,row)) for row in a]
    v = Q(1)
    for i in range(len(a)):
        j = next(j for j in range(i,len(a)) if a[j][i])
        if i != j:
            a[i],a[j] = a[j],a[i]
            v = -v
        v *= a[i][i]
        for j in range(i+1,len(a)):
            k = a[j][i]/a[i][i]
            a[j] = [x-k*y for x,y in zip(a[j],a[i])]
    return v


def contact(z,a,f2,f3,f4):
    b = 4*z*z*f2-a*a
    d = b*b-64*f4*z**6
    r = 8*z**4*f3-a*b
    e = -d*d-4*a*r*d-4*b*r*r
    L = d*d+4*a*r*d+8*b*r*r
    H = d**3+8*a*d*d*r+8*b*d*r*r+16*a*a*d*r*r+32*a*b*r**3+16*r**4
    return H,-8*z*z*r*L,z*(H*H-4*a*r*L*H+2*e*L*L)


def line(x,y,z,c):
    return contact(z,3*y*y*c-4*x**3,3*y*c*c-6*x*x,c**3-4*x,-1)


def verify():
    xx,yy,zz = power(X,4),power(Y,3),power(Z,2)
    assert [b-a-c for a,b,c in zip(xx,yy,zz)] == [0,K]+[0]*11
    assert gcd(X[0],Y[0],Z[0]) == (2*11*17*1069)**2
    for p in (17,1069):
        assert all(p%i for i in range(2,isqrt(p)+1))
        for f,e in ((X,2),(Y,3),(Z,4)):
            assert all(b%p**e == 0 for b in f)
            assert f[0]%p**(e+1) != 0
    for p in (2,11):
        for f in (X,Y,Z):
            h = len(f)-1
            for i in range(h+1):
                from math import comb
                assert sum(f[j]*comb(j,i)*887**(j-i)
                           for j in range(i,h+1))%p**(h-i)==0
    for p,e in ((2,2),(3,0),(7,0),(11,2)):
        assert all(coef % p**e == 0 for coef in Y)
        assert Y[0] % p**(e+1) and Y[-1] % p**(e+1)
    roots = [s for s in range(11)
             if sum(y//121*s**i for i,y in enumerate(Y)) % 11 == 0]
    assert roots == [2,7]
    assert pow(K//11**12,5,11) == 10
    print("Binary identity and local divisibilities verified.")
    F = convolution([4,0,1],[16,96,136,56,1])
    G = [96,528,720,360,150,73,2]
    mat = [[0]*k + p + [0]*(5-k) for p in [F,G] for k in range(6)]
    assert abs(det(mat)) == 2**57
    for p in (5,7,11):
        for x,y,z in product(range(p),repeat=3):
            if (x,y,z) != (0,0,0):
                assert any(line(x,y,z,c)[0]%p for c in range(p))
    print("Resultant and all nonzero triples over F_5, F_7, F_11 verified.")
    x,y,z = X[0],Y[0],Z[0]
    h,u,v = line(x,y,z,0)
    assert h and v and x*h+u and y
    for p in (17,1069):
        # Variable i is a square root of -1. Normalize c=1 by
        # taking b/c^4 and n/c^12, or check the leading coefficients.
        for i in range(p):
            if i*i%p==p-1:
                # Nonzero top coefficient of r L as a polynomial in b
                assert (24*i**4*(-64*i**6)**2)%p != 0
    print("Nonzero auxiliary coordinates and reciprocal chart verified.")


if __name__ == "__main__":
    verify()
