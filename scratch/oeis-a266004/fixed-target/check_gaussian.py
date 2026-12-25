#!/usr/bin/env python3
"""Finite 2-adic check in A266004Gaussian.tex. Uses exact integer arithmetic."""
from itertools import product

# (h, p, q, r, s, determinant)
ROWS = (
    (1, -1, 1, -1, 0, 1),
    (1, 1, 1, -1, 0, 1),
    (1, -2, 0, 0, -1, 2),
    (1, -2, 0, -2, -1, 2),
    (1, 2, 0, -2, 1, 2),
    (1, -2, 2, 0, -1, 2),
    (2, -2, 0, -1, -1, 2),
    (2, 0, 2, -1, -1, 2),
    (2, 0, 2, -1, 1, 2),
    (2, 2, 0, -1, 1, 2),
    (2, 2, 0, -3, 1, 2),
    (2, 0, 2, -1, 0, 2),
    (2, -2, 2, 0, -1, 2),
    (2, 2, 2, -2, -1, 2),
    (2, 2, 0, -1, 2, 4),
    (4, -4, 0, -1, -1, 4),
    (4, 0, 4, -1, -1, 4),
    (4, 0, 4, -1, 1, 4),
    (4, 4, 0, -1, 1, 4),
    (4, 4, 0, -3, 1, 4),
    (4, -8, 0, -1, -1, 8),
    (4, -4, 4, -1, -1, 8),
    (4, 0, 8, -1, 1, 8),
    (4, 8, 0, -1, 1, 8),
    (4, -8, 0, -3, -1, 8),
    (4, 4, 4, -3, -1, 8),
    (4, -4, 4, -3, 1, 8),
    (4, 8, 0, -3, 1, 8),
    (4, 0, 8, -1, -3, 8),
    (4, -8, 0, -9, -1, 8),
    (4, -2, 2, -1, 0, 2),
    (4, -4, 0, 0, -1, 4),
    (4, 2, 2, -1, 1, 4),
    (4, 2, -2, -1, 3, 4),
    (4, -4, 4, 0, -1, 4),
)


def divides(a, b):
    return b % a == 0


def sample(n, row):
    h, p, q, r, s, delta = row
    assert h in (1, 2, 4) and delta == p*s-q*r and delta > 0
    a, b = -(h*h+n*(r*r+s*s)), -(p*p+q*q)
    X, W = s*a-q*b, p*b-r*a
    if not divides(2*delta, X) or not divides(2*delta, W):
        return None
    u, v = X//(2*delta), W//(2*delta)
    assert 2*(p*u+q*v) == a and 2*(r*u+s*v) == b
    Y = u*u+v*v+2*n*(p*r+q*s)
    P = (u**3-3*u*v*v+n*(p**3-3*p*q*q)+n*n*(r**3-3*r*s*s)
         -3*n*(u*(p*r-q*s)-v*(p*s+q*r)))
    Z = (3*u*u*v-v**3+n*(3*p*p*q-q**3)+n*n*(3*r*r*s-s**3)
         -3*n*(v*(p*r-q*s)+u*(p*s+q*r)))
    assert Y**3 == P*P+Z*Z+n*h**6
    if not (divides(h*h, Y) and divides(h**3, P) and divides(h**3, Z)):
        return None
    if (Z//h**3 - n) % 2:
        return None
    return P//h**3


def check_rows():
    for a in range(512):
        k = 4 if a % 16 == 8 else 1
        for row, sign in product(ROWS, (1, -1)):
            for j in range(4):
                p = sample(a+512*j, row)
                if p is None or (sign*p-k) % (8*k):
                    break
            else:
                break
        else:
            raise AssertionError(f'uncovered class {a}')
    print('All 512 classes pass with four samples, one row and one sign per class.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    check_rows()
