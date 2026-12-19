"""Compare exact residue triple counts and the proposed ray character formula.

Pure Python, no third-party dependencies. Prime powers are handled in the note.
"""
from collections import Counter
from math import isqrt
from sys import argv


def primes_below(bound):
    for p in range(5, bound):
        if all(p % j for j in range(2, isqrt(p)+1)):
            yield p


def residue_counts(p):
    squares = Counter(t**2 % p for t in range(p))
    fourths = Counter(t**4 % p for t in range(p))
    cubes = Counter(t**3 % p for t in range(p))
    diffs = [0] * p
    counts = [0] * p
    for y, cy in cubes.items():
        for z, cz in squares.items():
            diffs[y-z] += cy*cz
    for x, cx in fourths.items():
        for d, cd in enumerate(diffs):
            counts[d-x] += cd*cx
    return counts


def quartic_term(p):
    """Choose a primary Gaussian prime above p and evaluate R at it."""
    if p % 12 != 1:
        return lambda n: 0

    square = {u*u:u for u in range(2,isqrt(p)+1,2)}
    for a in range(1,isqrt(p)+1,2):
        b = square.get(p-a*a)
        if b:
            break
    else:
        raise AssertionError(p)
    if (a+b)%4 != 1:
        a = -a
    i_mod_p = -a*pow(b,-1,p)%p
    assert i_mod_p**2%p==p-1 and (a+b)%4==1
    # Identify R in mu_4 by its reduction in F_9, in the basis (1,i).
    sign = (-1)**((p-1)//4)
    roots_mod_three = [(1,0),(0,1),(2,0),(0,2)]
    R = roots_mod_three.index((sign*a%3, sign*b%3))
    quartic_logs = {pow(i_mod_p,j,p):j for j in range(4)}

    def trace(n):
        chi = quartic_logs[pow(n,(p-1)//4,p)]
        return (2,0,-2,0)[(R-chi)%4]
    return trace


def verify(p):
    C=residue_counts(p)
    q=quartic_term(p)
    assert C[0]==p*p
    for n in range(1,p):
        cube_trace = 0 if p%3==2 else 2 if pow(n,(p-1)//3,p)==1 else -1
        target = p*p + p*cube_trace*((-1)**((p-1)//2)+q(n))
        assert target==C[n], (p,n,C[n],target)
    return len(C)


if __name__ == "__main__":
    bound=int(argv[1]) if len(argv)>1 else 2000
    primes=list(primes_below(bound))
    total=sum(verify(p) for p in primes)
    print(f"Exact counts agree for all {total} targets over {len(primes)} primes 5<=p<{bound}.")
