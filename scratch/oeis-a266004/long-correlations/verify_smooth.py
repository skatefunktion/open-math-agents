#!/usr/bin/env python3
"""Check all A266004Smooth certificates with Python integers, then solve named n.
Example: python3 verify_smooth.py 1 50 384 35027750054222100000000000
Needs A266004Smooth.lean in the same directory. Uses only the standard library.
"""
import argparse
from math import isqrt, prod
from pathlib import Path
import re

PRIMES = (2, 3, 5, 7)
COUNT = 12**4
HEIGHT = 1011**3
BLOCK = re.compile(
    r"private theorem c(\d+) : Span (\d+) (\d+) :=\s+"
    r"certified (\d+) (\d+) 0x([0-9a-f]+) \(by decide \+kernel\)"
)


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def basis(i):
    return prod(p**(i // 12**j % 12) for j, p in enumerate(PRIMES))


def verify(n, w, positive=True, quadratic=False):
    x, y, z = w
    check(n > 0 and y > 0 and min(x, z) >= int(positive), (n, w))
    check(y**3 == x**4 + z**2 + n and 50*y**3 <= HEIGHT*n, (n, w))
    if quadratic:
        check(y <= n*n, (n, w, "quadratic bound"))


def certificates():
    txt = Path(__file__).with_name("A266004Smooth.lean").read_text(encoding="utf-8")
    certs = []
    tight = []
    for tag, start, size, count, idx, digits in BLOCK.findall(txt):
        check(int(tag) == int(start) == int(idx) == len(certs), (tag, idx))
        check(int(size) == int(count) and len(digits) == 28 * int(size), tag)
        compressed = int(digits, 16)
        for _ in range(int(count)):
            compressed, s = divmod(compressed, 2**112)
            s, x = divmod(s, 2**25)
            z, y = divmod(s, 2**35)
            n = basis(len(certs))
            verify(n, (x, y, z))
            if 50*y**3 == HEIGHT*n:
                tight.append(n)
            certs.append((x, y, z))
        check(compressed == 0, tag)
    check(len(certs) == COUNT and tight == [50], "incomplete certificate")
    return certs


def tiny(n):
    for y in range(1, n*n+1):
        delta = y**3 - n
        if delta >= 0:
            for x in range(int(n > 1), isqrt(isqrt(delta))+1):
                z = isqrt(delta - x**4)
                if (z or n == 1) and x**4 + z*z == delta:
                    return x, y, z
    raise ArithmeticError(n)


def sharpness():
    pairs = 0
    for y in range(1011):
        d = y**3 - 50
        if d >= 0:
            for x in range(isqrt(isqrt(d))+1):
                pairs += 1
                check(isqrt(d-x**4)**2 != d-x**4, (x, y))
    check(pairs == 103984, pairs)
    verify(50, (78, 1011, 31565), quadratic=True)
    return pairs


def twelfth_root(n):
    lo, hi = 0, 1 << ((n.bit_length()+11)//12)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**12 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def solve(n, certs):
    if n <= 0:
        raise ValueError("n must be positive")
    if n < 30:
        xyz = tiny(n)
    else:
        rem, u, i = n, 1, 0
        for j, p in enumerate(PRIMES):
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            u *= p**(e//12)
            i += (e % 12)*12**j
        t = twelfth_root(rem)
        if t**12 != rem:
            return None
        u *= t
        x, y, z = certs[i]
        xyz = x*u**3, y*u**4, z*u**6
    verify(n, xyz, positive=n>1, quadratic=True)
    return xyz


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int, nargs="*")
    args = p.parse_args()
    certs = certificates()
    print(f"{len(certs)} verified base triples. Equality only at base n = 50.")
    print(f"{sharpness()} admissible (x,y) checked below y = 1011 at n = 50.")
    for n in range(1, 30):
        solve(n, certs)
    print("All n from 1 to 29 satisfy both upper bounds.")
    for n in args.n:
        xyz = solve(n, certs)
        if xyz is None:
            print(f"n = {n} is outside the certified family.")
        else:
            print(f"n = {n}   (x,y,z) = {xyz}")


if __name__ == "__main__":
    main()
