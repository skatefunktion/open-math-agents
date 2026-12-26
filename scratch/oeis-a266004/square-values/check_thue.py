"""Check the cubic formulas and the necessary residue condition at small inputs."""
from math import gcd, isqrt

def sieve(u):
    """Return a witness for the residue condition, if one exists."""
    assert gcd(u, 6) == 1
    for B in range(1, isqrt(u // 3) + 1):
        for A in range(1, isqrt(u - 3 * B**2) + 1):
            d = A**2 + 3 * B**2
            if u % d or gcd(A, B) != 1:
                continue
            if any(d % (i**3) == 0 for i in range(2, isqrt(d) + 1)):
                continue
            if (u - d * B) % 9 and (u + d * B) % 9:
                continue
            r = 1
            while d * r**3 <= u:
                U, rem = divmod(u, d * r**3)
                if rem == 0 and gcd(d, U) == 1:
                    assert (U - B) % 9 == 0 or (U + B) % 9 == 0
                    return d, r, A, B
                r += 1

def check():
    assert not sieve(13) and not sieve(169) and sieve(7)
    for a in range(-5, 6):
        for b in range(-5, 6):
            S, T = a**3 - 9*a*b*b, 3*b*(a*a - b*b)
            for A in range(-4, 5):
                for B in range(-4, 5):
                    d = A*A + 3*B*B
                    U, Z = B*S + A*T, A*S - 3*B*T
                    assert d*(a*a + 3*b*b)**3 == Z*Z + 3*U*U
                    assert U % 3 == 0 or U % 9 in (B % 9, -B % 9)
    count = hit = 0
    for u in range(1, 1501):
        if gcd(u, 6) != 1:
            continue
        count += 1
        assert (4*u**2+1)**3 == 1 + (8*u**3+3*u)**2 + 3*u**2
        witness = sieve(u)
        hit += bool(witness)
        for y in range(1, 4001):
            q = y**3 - 3*u**2
            if q >= 0 and isqrt(q)**2 == q:
                assert witness, (u, y)
    print(f"Residue test excludes x=0 for {count-hit} of {count} inputs u <= 1500 coprime to 6.")
    print("All cubic identities and bounded consistency checks passed.")

if __name__ == "__main__":
    check()
