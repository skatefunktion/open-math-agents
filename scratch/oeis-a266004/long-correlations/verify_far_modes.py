"""Finite algebra and power checks for FarModes.tex. Not an asymptotic proof."""
from fractions import Fraction as F
from math import gcd, pi
from cmath import exp


def omega(m):
    count = 0
    for p in range(2, m + 1):
        if m % p == 0:
            count += 1
            while m % p == 0:
                m //= p
    return count


def check_coefficients():
    switches = roots = quadratics = 0
    for d in range(2, 14):
        for s in range(1, 11):
            m = s*d
            phase = [exp((2j*pi*r)/m) for r in range(m)]
            for j in (-2, 1, 3, 6, 12):
                # Every possible right side modulo m, including the singular class.
                vals = [0j]*m
                for v in range(m):
                    vals[v*v % m] += phase[j*v % m]
                assert max(map(abs, vals)) <= 4**omega(m)*gcd(m, j) + 1.e-8
                roots += m
            for a in range(1, d):
                if gcd(a, d) > 1:
                    continue
                for k in (-s, s):
                    for linear in range(d):
                        val = sum(phase[(s*(linear*h - a*k*h*h)) % m]
                                  for h in range(d))
                        assert abs(val)**2 <= 2*d*gcd(k, d) + 1.e-8
                        quadratics += 1
                    # Verify the character switch as multisets of exact phase numerators.
                    classes = [[] for _ in range(m)]
                    for v in range(m):
                        classes[v*v % m].append(v)
                    for D in range(m):
                        for j in (-3, 0, 5):
                            lhs = sorted((j*v + a*r*s) % m for r in range(d)
                                         for v in classes[(D-k*r) % m])
                            rhs = sorted((j*v + (k//s)*a*(D - v*v)) % m
                                         for v in range(m) if (D-v*v) % s == 0)
                            assert lhs == rhs
                            switches += 1
    print(f'{switches} exact character switches, {roots} root sums, '
          f'{quadratics} quadratic sums passed')


def check_powers():
    tau, eta = F(1, 256), F(1, 200)
    for cap, cost, power in ((F(11,64), F(1), F(4,3)),
                             (F(9,32), F(5,8), F(5,6))):
        for b in (F(0), cap):
            j0 = F(3,16) - cost*b
            assert j0 > 0
            assert b + tau + eta < F(3,10)
            assert b + j0 + eta < F(1,3)
            assert -F(1,4) + tau + j0/3 + power*b == tau-j0
            assert b-F(1,2) <= tau-j0
        assert 2*tau-j0 == (-F(1,128) if cost == 1 else -F(1,256))
    assert tau/78 == F(1,19968)
    average = 2*tau - F(1,2) + 1 - F(9,16)
    assert average == -F(7,128)
    assert average + F(1,128) == -F(3,64)
    print("All endpoint, truncation, balance and mean exponents passed exactly")


if __name__ == '__main__':
    check_coefficients()
    check_powers()
