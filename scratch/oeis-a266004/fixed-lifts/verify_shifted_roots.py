"""Finite checks for ShiftedRoots.tex. Python 3.9+, no packages.

Density, coefficient, and divisor-switch counts use exact integers.
Complex phases and square-root identities are checked numerically.
These examples do not verify the asymptotic estimates.
"""

from collections import Counter
from cmath import exp
from functools import lru_cache
from math import gcd, pi, sqrt


def divisors(d):
    return [j for j in range(1, d+1) if d % j == 0]


@lru_cache(None)
def mu(n):
    if n == 1:
        return 1
    return -sum(mu(j) for j in divisors(n) if j < n)


@lru_cache(None)
def ram(d, t):
    return sum(k*mu(d//k) for k in divisors(gcd(d, t)))


def check_local():
    checks = 0
    for n in (1, 17, 432, 4974):
        A = {}
        for d in range(1, 18):
            residues = Counter((y**3-x**4-z*z-n) % d
                               for x in range(d) for y in range(d) for z in range(d))
            A[d] = sum(v * ram(d, r) for r, v in residues.items())
            # Multiply rho(d) = sum_{j|d} A_j by d^3.
            assert d * residues[0] == sum((d//j)**3 * A[j] for j in divisors(d))
            checks += 1
    print(checks, "local density identities passed.")


def check_frequency():
    # Work in Z[t]/(t^q-1). A full sum of phases at each reduced
    # denominator cancels unless the complementary divisor divides h.
    def phase(q, h, r):
        return exp(2j*pi*(h*r % q)/q)
    checks = 0
    for q in range(1, 31):
        for h in (0, 1, 2, -3, 4, 6, 11, 14, 21):
            for D in range(q):
                lhs = [0]*q
                rhs = [0]*q
                for r in range(q):
                    if (r*r-D) % q == 0:
                        lhs[h*r % q] += q
                for d in divisors(q):
                    l = q//d
                    for r in range(q):
                        rhs[h*r % q] += ram(l, (D-r*r) % l)
                assert lhs == rhs
                total = 0j
                for d in divisors(gcd(q, h)):
                    l = q//d
                    total += d*sum(phase(l, h//d, r)*ram(l, (D-r*r) % l)
                                   for r in range(l))
                assert abs(total-sum(v*phase(q, 1, j) for j, v in enumerate(lhs))) < 1e-8
                checks += 1
    print(checks, "root coefficient identities passed, with numerical phase reduction.")


def check_switch():
    for D in (31, 36, 121, 113, 219, 1849):
        root_side = Counter()
        switched = Counter()
        for q in range(13, 37):
            for z in range(1, 48):
                k, r = divmod(D-z*z, q)
                if r == 0:
                    root_side[q, z, k] += 1
        for z in range(1, 48):
            diff = D-z*z
            if diff == 0:
                for q in range(13, 37):
                    switched[q, z, 0] += 1
                continue
            for k0 in divisors(abs(diff)):
                k = k0 if diff > 0 else -k0
                q = diff//k
                if 13 <= q < 37:
                    switched[q, z, k] += 1
                    assert abs((z-sqrt(D))/q + k/(z+sqrt(D))) < 1e-12
        assert root_side == switched
    print("Divisor switch with both signs and exact roots passed.")


def check_poisson():
    # Numerical Fourier sign/scale check with the self-dual Gaussian.
    for H in (2.5, 4.5, 8.0):
        for b in (6.0, 9.2, 13.5):
            for t in (0, 0.1, 0.3, 0.91):
                lhs = sum(exp(-pi*((h-b)/H)**2 + 2j*pi*h*t)
                          for h in range(-90, 91))/H
                rhs = sum(exp(-pi*(H*(m+t))**2 + 2j*pi*b*(m+t))
                          for m in range(-12, 13))
                assert abs(lhs-rhs) < 1e-12
    print("Numerical Poisson signs and frequency normalization passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_local()
    check_frequency()
    check_switch()
    check_poisson()
