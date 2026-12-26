"""Finite checks for PrimeAlmostAll.tex. No test implies an asymptotic estimate."""
from collections import Counter
from math import gcd


def phi(q):
    return sum(gcd(v, q) == 1 for v in range(q))


def compatible(q, m, r):
    return [v for v in range(q) if gcd(v, q) == 1 and (v-r) % gcd(m, q) == 0]


def counts(q, x, m, r):
    t = compatible(q,m,r)
    assert len(t)*phi(m) == phi(m*q//gcd(q,m))
    # The unnormalized probability numerator for uniform y,z and v.
    square = Counter((-z*z) % q for z in range(q))
    other = Counter((y**3-(x*v)**4) % q for y in range(q) for v in t)
    sol = Counter()
    for s, h in square.items():
        for a, b in other.items():
            sol[(s+a) % q] += h*b
    assert sum(sol.values()) == q*q*len(t)
    assert min(sol[n] for n in range(q)) > 0
    return sol, q*len(t)


def test():
    checked = 0
    for ell in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]:
        for x,m,r in [(1,1,1),(2,9,4),(3,8,3),(7,15,11)]:
            for k in [1,2] if ell <= 13 else [1]:
                q = ell**k
                c, den = counts(q,x,m,r)
                if (6*x*m) % ell:
                    if k == 1:
                        assert c[0] == den
                        assert all(abs(c[n]-den)*ell <= 10*den for n in range(q))
                    else:
                        prev, de = counts(ell,x,m,r)
                        assert all(c[n]*de == prev[n % ell]*den for n in range(q))
                checked += q
    for x,m,r,k in [(1,1,1,6),(1,8,3,7),(2,1,1,14)]:
        q = 2**k
        t = compatible(q,m,r)
        step = 2**(k-1)//(4*x**4)
        for v in t:
            assert (v+step-r) % gcd(q,m) == 0
            assert ((x*(v+step))**4-(x*v)**4) % q == q//2
    print(checked, "local probabilities checked, including lifting and unit class sizes.")
    print("Dyadic character cancellation by shifts checked for three test cases.")


if __name__ == '__main__':
    test()
