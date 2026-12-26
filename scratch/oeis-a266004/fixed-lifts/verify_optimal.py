"""Exhaustive finite checks for A266004Optimal.tex. Python 3, standard library."""

from math import gcd
from itertools import product


# Coefficients in ascending order of T in X(T,1), Y(T,1), Z(T,1).
X = [241704256196473048, 1333585480397148, -15345104413056, 159844837636]
Y = [
    157651125113876222461028,
    6355834192777553264000,
    -32052227825917514952,
    -371822109997955584,
    2904860234359028,
]
Z = [
    -22477424436997266122645473741886744,
    -4070276608558240730892370935117696,
    -8720726668509863044939262652984,
    703703443226724158563719680768,
    -1760958358185824343908361384,
    -29657013746713604728232448,
    154463613264133357959544,
]
K = 7530804509065488 * 23518**12


def primes(n):
    sieve = bytearray([1]) * (n + 1)
    for k in range(2, n + 1):
        if sieve[k]:
            yield k
            sieve[k * k : n + 1 : k] = bytes(len(range(k * k, n + 1, k)))


def test(y, B, p):
    # division polynomials U_k = psi_k / (2z)^[k even]
    z2 = (y**3 - B) % p
    E = 4 * z2 % p
    U = [0, 1, 1, 3 * y * (y**3 - 4 * B) % p, 2 * (y**6 - 20 * B * y**3 - 8 * B**2) % p]
    for k in range(5, 13):
        m = k // 2
        if k % 2:
            a = U[m + 2] * U[m] ** 3
            b = U[m - 1] * U[m + 1] ** 3
            u = a - b * E**2 if m % 2 else a * E**2 - b
        else:
            u = U[m] * (U[m + 2] * U[m - 1] ** 2 - U[m - 2] * U[m + 1] ** 2)
        U.append(u % p)
    A = U[11]
    C = (y * A * A - E * U[10] * U[12]) % p
    return (y * A * C * (C**3 - 4 * B * A**6)) % p


def contact(x, y, z2, c, p, recip=False, n=0, first=False):
    """Return first two numerators and a common denominator, with second contact by default."""
    if recip:
        a = c**3 % p
        f2 = 3 * c * c * y % p
        f3 = 3 * c * y * y % p
        f4 = (y**3 - n) % p
    else:
        a = (3 * y * y * c - 4 * x**3) % p
        f2 = (3 * y * c * c - 6 * x * x) % p
        f3 = (c**3 - 4 * x) % p
        f4 = -1
    b = (4 * z2 * f2 - a * a) % p
    d = (b * b - 64 * f4 * z2**3) % p
    r = (8 * z2 * z2 * f3 - a * b) % p
    L = (d * d + 4 * a * r * d + 8 * b * r * r) % p
    H = (
        d**3
        + 8 * a * d * d * r
        + 8 * b * d * r * r
        + 16 * a * a * d * r * r
        + 32 * a * b * r**3
        + 16 * r**4
    ) % p
    U = -8 * z2 * r * L % p
    if first:
        H, U = d, 8 * z2 * r % p
    if recip:
        return H, (y * U + c * H) % p, U
    return (x * H + U) % p, (y * H + c * U) % p, H


def abc(f, t, p):
    w = 0
    for a in f[::-1]:
        w = (w * t + a) % p
    return w


def check(p, n):
    """Find the original-surface slopes and V for one twelfth-power class."""
    coeff_exponents = (2, 3, 4) if p in (17, 1069) else (0, 0, 0)
    cut = 12 if p in (17, 1069) else 0
    # V=1/w normally, V=1/(p*w) when cut=12. At 17, p^12/K vanishes.
    for w in range(1, p):
        t = 0 if p == 17 else n * pow(w, 12, p) * pow(K // p**cut, -1, p) % p
        x, y, z = (
            abc([j // p**m for j in f], t, p) * pow(w, -len(f) + 1, p) % p
            for f, m in zip([X, Y, Z], coeff_exponents)
        )
        if cut:
            if x * y * z % p == 0:
                continue
            assert (z * z + x**4) % p == 0
            slope = y * pow(x, -1, p) % p
            pts = (contact(0, b, -1, slope, p, True, n) for b in range(p))
        else:
            assert (y**3 - x**4 - z * z - n) % p == 0
            pts = (contact(x, y, z * z, t, p) for t in range(p))
        for x1, y1, h in pts:
            if not h:
                continue
            A = x1 * pow(h, -1, p) % p
            C = y1 * pow(h, -1, p) % p
            for d in range(p):
                a, b, h1 = contact(A, C, (C**3 - A**4 - n) % p, d, p, first=True)
                if not h1:
                    continue
                a = a * pow(h1, -1, p) % p
                b = b * pow(h1, -1, p) % p
                for c in range(p):
                    x2, y2, h2 = contact(a, b, (b**3 - a**4 - n) % p, c, p, first=True)
                    if not h2:
                        continue
                    x2 = x2 * pow(h2, -1, p) % p
                    y2 = y2 * pow(h2, -1, p) % p
                    if test(y2, x2**4 + n, p):
                        return True
    return False


def reps(p):
    e = gcd(12, p - 1)
    done = set()
    yield 0
    for j in range(1, p):
        a = pow(j, (p - 1) // e, p)
        if a not in done:
            done.add(a)
            yield j
        if len(done) == e:
            break


def regular(x, y, z2, c):
    # Nonvanishing condition (good) evaluated over the integers.
    a = 3 * y * y * c - 4 * x**3
    b = 4 * z2 * (3 * y * c * c - 6 * x * x) - a * a
    d = b * b + 64 * z2**3
    r = 8 * z2 * z2 * (c**3 - 4 * x) - a * b
    L = d * d + 4 * a * r * d + 8 * b * r * r
    E = -d * d - 4 * a * r * d - 4 * b * r * r
    H = (
        d**3
        + 8 * a * d * d * r
        + 8 * b * d * r * r
        + 16 * a * a * d * r * r
        + 32 * a * b * r**3
        + 16 * r**4
    )
    Y = y * H - 8 * z2 * c * r * L
    Z2 = z2 * (H**2 - 4 * a * r * L * H + 2 * E * L * L) ** 2
    Y3 = Y**3 * H
    b2 = 4 * Z2 - 3 * Y3
    R3 = 8 * Z2**2 - 9 * Y3 * b2
    return Y * H * Z2 * b2 * R3 * (9 * Y3 * b2**2 + 8 * Z2 * R3)


def move(x, u, v, c, p=11):
    d = pow(3, -1, p)
    a = (4 * x**3 - 3 * u * u * c) * d % p
    f2 = (6 * x * x - 3 * u * c**2) * d % p
    f3 = (4 * x - c**3) * d % p
    f4 = d
    b = (4 * v * v * f2 - a * a) % p
    D = (b * b - 64 * v**6 * f4) % p
    if D % p == 0:
        return None
    R = (8 * v**4 * f3 - a * b) % p
    s = 8 * v * v * R * pow(D, -1, p) % p
    V = v * (D * D + 4 * a * R * D + 8 * b * R * R) * pow(D, -2, p) % p
    return ((x + s) % p, (u + c * s) % p, V)


def reciprocal(c, B, n, p=11):
    d = pow(3, -1, p)
    a = -(c**3) * d % p
    f2 = -3 * c**2 * B * d % p
    f3 = -3 * c * B**2 * d % p
    f4 = (n - B**3) * d % p
    b = (4 * d * f2 - a * a) % p
    D = (b * b - 64 * d**3 * f4) % p
    R = (8 * d * d * f3 - a * b) % p
    if R % p == 0:
        return None
    x = D * pow(8 * d * R, -1, p) % p
    u = (c * x + B) % p
    val = (x**4 + n - u**3) * d % p
    return x, u, val, (u**3 + 4 * val) % p, (3 * u**3 + 8 * val) % p


def ordinary(x, y, z, c, p, first):
    a = 3 * y * y * c - 4 * x**3
    b = 4 * z * z * (3 * y * c * c - 6 * x * x) - a * a
    d = b * b + 64 * z**6
    r = 8 * z**4 * (c**3 - 4 * x) - a * b
    L = d * d + 4 * a * r * d + 8 * b * r * r
    E = -d * d - 4 * a * r * d - 4 * b * r * r
    H = (
        d**3
        + 8 * a * d * d * r
        + 8 * b * d * r * r
        + 16 * a * a * d * r * r
        + 32 * a * b * r**3
        + 16 * r**4
    )
    if first:
        s = 8 * z * z * r * pow(d, -1, p)
        w = z * L * pow(d, -2, p)
    else:
        s = -8 * z * z * r * L * pow(H, -1, p)
        w = z * (H * H - 4 * a * r * L * H + 2 * E * L * L) * pow(H, -2, p)
    return (x + s) % p, (y + c * s) % p, w % p


def leading_path(p, ks):
    """Check the common leading values at s=0, with the full addition chain."""
    x, y, z = X[0] % p, Y[0] % p, Z[0] % p
    out = [(x, y, z)]
    x, y, z = ordinary(x, y, z, ks[0], p, False)
    out.append((x, y, z))
    x, y, z = ordinary(x, y, z, ks[1], p, True)
    out.append((x, y, z))
    assert (y**3 - x**4 - z**2) % p == 0
    x, y, z = ordinary(x, y, z, ks[2], p, True)
    out.append((x, y, z))
    Y0, Z0 = y, z
    for k in range(2, 12):
        slope = (
            3 * y * y * pow(2 * z, -1, p) % p
            if k == 2
            else (z - Z0) * pow(y - Y0, -1, p) % p
        )
        y = (slope * slope - Y0 - y) % p
        z = (slope * (Y0 - y) - Z0) % p
        assert (y**3 - x**4 - z**2) % p == 0
    out.append((x, y, z))
    B = x**4
    u = (4 * B - y**3) * pow(3 * y * y, -1, p) % p
    v = z * (y**3 + 8 * B) * pow(9 * y**3, -1, p) % p
    out.append((x, u, v))
    x, u, v = move(x, u, v, ks[3], p)
    out.append((x, u, v))
    x, u, v = move(x, u, v, ks[4], p)
    out.append((x, u, v))
    y = (u**3 + 4 * v * v) * pow(u, -2, p) % p
    z = v * (3 * u**3 + 8 * v * v) * pow(u, -3, p) % p
    assert (y**3 - x**4 - z**2) % p == 0
    if x * y * z % p:
        return out + [(x, y, z)]


def verify():
    assert leading_path(67, [0] * 5) == [
        (29, 27, 31),
        (49, 27, 47),
        (30, 27, 45),
        (55, 27, 32),
        (55, 1, 13),
        (55, 66, 18),
        (30, 66, 13),
        (13, 66, 37),
        (13, 48, 36),
    ]
    print("The leading path modulo 67 passed.")
    # Binary identity checked at 13 points. All terms have degree at most 12.
    for t in range(13):
        x, y, z = (sum(a * t**i for i, a in enumerate(f)) for f in (X, Y, Z))
        assert y**3 - x**4 - z**2 == K * t
    assert gcd(X[0], Y[0], Z[0]) == (2 * 11 * 17 * 1069) ** 2
    for p, ks in ((2, (3, 2, 3)), (3, (0, 0, 0)), (7, (0, 0, 1))):
        for f, k in zip((X, Y, Z), ks):
            assert f[0] % p**k == 0 and f[0] % p ** (k + 1) != 0
    for p, ks in ((11, (2, 2, 3)), (17, (2, 3, 4)), (1069, (2, 3, 4))):
        for f, k in zip((X, Y, Z), ks):
            assert all(a % p**k == 0 for a in f) and f[0] % p ** (k + 1) != 0
    assert [i for i in range(11) if not abc([a // 121 for a in Y], i, 11)] == [2, 7]
    print("Binary identity and valuation data passed.")

    # Both pure coefficients of Y have the least possible valuation.
    for p, d in [(2, 4), (3, 1), (7, 1)]:
        assert all(y % d == 0 for y in Y)
        assert all(y // d % p != 0 for y in (Y[0], Y[-1]))
    for t in range(128):
        x, y, z = (abc(f, t, 128) for f in (X, Y, Z))
        if t % 2:
            assert x % 16 == 8 and y % 32 == 16 and z % 128 == 0
        else:
            assert x % 8 == 0 and y % 8 == 4 and z % 16 == 8
    for t in range(27):
        x, y, z = (abc(f, t, 27) for f in (X, Y, Z))
        if t % 3 == 2:
            assert x % 3 == 0 and x % 9 != 0 and y % 9 == 0 and z % 9 == 0 and z != 0
        else:
            assert x % 3 and y % 3 == 2 and z % 3
    for t in range(49):
        x, y, z = (abc(f, t, 49) for f in (X, Y, Z))
        if t % 7 == 4:
            assert x % 7 == y == z % 7 == 0 and z != 0
        else:
            assert x % 7 and y % 7 and not z % 7
    print("All exceptional initial reductions at 2, 3 and 7 passed.")

    count = 0
    for p in primes(37000):
        if p in (2, 3, 7, 11):
            continue
        residues = list(reps(p))
        assert len(residues) == 1 + gcd(12, p - 1)
        for n in residues:
            assert check(p, n), (p, n)
            count += 1
    print("Original-surface contacts passed for", count, "prime and residue pairs.")
    g = gcd(*(regular(X[0], Y[0], Z[0] ** 2, c) for c in (0, 1)))
    assert g > 0
    for p in primes(37000):
        while g % p == 0:
            g //= p
    assert Z[0] ** 2 % g == 0
    print("Large-prime endpoint gcd passed.")

    for x, u, v in product(range(5), range(1, 5), range(5)):
        assert any((t := move(x, u, v, c, 5)) is not None and t[1] for c in range(5))
    for u, v in product(range(1, 11), repeat=2):
        if (u**3 + 3 * v**2) % 11:
            continue
        V = next(w for w in range(v, 121, 11) if not (u**3 + 3 * w * w) % 121)
        ok = False
        for c in range(11):
            t = move(0, u, v, c)
            if t is None or not (t[0] and t[2] and t[1] == 0):
                continue
            # The finite difference divided by 11 is the partial derivative at c.
            if move(0, u, V, c, 121)[1] != move(0, u, V, c + 11, 121)[1]:
                ok = True
                break
        assert ok, (u, v)
    for c, n in product(range(1, 11), range(11)):
        assert any((t := reciprocal(c, B, n)) is not None and all(t) for B in range(11))
    print("Twisted contacts at 5 and 11 passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
