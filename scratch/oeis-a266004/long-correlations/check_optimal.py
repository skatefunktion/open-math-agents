"""Bounds and interval diagnostics for the minimum-span filter. Requires mpmath."""
from fractions import Fraction as F
from mpmath import iv


def absolute_bounds():
    h0 = F(3,16)+F(7,8*9)
    c = 2*(h0 + F(5,4*9))
    assert h0 == F(41,144) and c == F(61,72)
    lower = 1-c/(1-c*c/6)
    assert lower > 0
    print("Lower bound for each first difference through the center:", lower)
    return lower


def intervals(bound):
    iv.dps = 110
    lower = absolute_bounds()
    cells = 0
    for m in range(1,bound+1):
        # Enclose each real coefficient throughout the product.
        p = [iv.mpf(1)]
        for j in range(1,2*m+1):
            a = -2*iv.cos(2*iv.pi*(iv.sqrt(m*m+j)-m))
            v = p+[iv.mpf(0),iv.mpf(0)]
            p = [v[k]+a*v[k-1]+v[k-2] for k in range(len(v))]
        assert all(p[k]-p[k-1] > iv.mpf(lower.numerator)/lower.denominator
                   for k in range(1,2*m+1))
        assert all(0 in p[k]-p[-1-k] for k in range(len(p)))
        cells += len(p)
    print(f"{cells} coefficient intervals through m={bound} passed.")


if __name__ == '__main__':
    intervals(32)
