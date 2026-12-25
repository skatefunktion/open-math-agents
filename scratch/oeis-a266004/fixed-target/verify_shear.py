"""Reproduce A266004Shear.tex using exact rational arithmetic in SymPy."""

import sympy as S

t, n, H, a, q, r, l, w, j = S.symbols("t n H a q r l w j")


def real_numerator(A, B, c, e, N, h2):
    """Rows (A+t*c,B+t*e), (c,e). Return h^3 P, L and both entries of u."""
    p, b = A + t * c, B + t * e
    D = A * e - B * c
    W, V = h2 + N * (b**2 + e**2), p**2 + c**2
    u, v = S.cancel((c * V - e * W) / (2 * D)), S.cancel((b * W - p * V) / (2 * D))
    F = (
        u**3
        - 3 * u * v**2
        + N * (p**3 - 3 * p * c**2)
        + N**2 * (b**3 - 3 * b * e**2)
        - 3 * N * (u * (p * b - c * e) - v * (p * e + c * b))
    )
    return F, S.cancel((c**3 - N * e**3) / (2 * D)), u, v


def remainder(F, L):
    g = S.Poly(S.cancel(-F / (3 * L**3)), t)
    assert g.degree() == 8 and g.LC() == 1
    root = S.Poly(t**4, t)
    for k in range(7, 3, -1):
        root += S.Poly(S.factor((g - root**2).nth(k) / 2) * t ** (k - 4), t)
    rem = g - root**2
    assert rem.degree() <= 3
    return root.as_expr(), [rem.nth(k) for k in range(4)]


def zero(expr):
    assert S.cancel(expr) == 0, expr


def check():
    F, L, u, v = real_numerator(S.Integer(3), 0, -1, 1, 1, S.Integer(1))
    assert (L, u.subs(t, 0), v.subs(t, 0), F.subs(t, 0)) == (
        -S.Rational(1, 3),
        -2,
        -5,
        121,
    )
    U, V, W = -2 - 5 * S.I, 3 - S.I, S.I
    zero(U**3 + V**3 + W**3 - 3 * U * V * W - (121 + 71 * S.I))
    assert 27**3 == 11**4 + 71**2 + 1
    # The degree-five case c^3 = n e^3 reduces to c=e=N=1.
    F, L, _, _ = real_numerator(a, 0, 1, 1, 1, H)
    assert L == 0 and S.Poly(S.cancel(F), t).degree() == 5
    zero(S.Poly(S.cancel(F), t).LC() + S.Rational(27, 4))
    for A, B, c, e, coeff in [
        (a, 0, 0, 1, -((3 * H + 4 * n) ** 3) / (216 * n**3)),
        (0, a, 1, 0, -S.Rational(8, 27)),
    ]:
        F, L, _, _ = real_numerator(A, B, c, e, n, H)
        zero(remainder(F, L)[1][2] - coeff)
    print("Degree five and both axis cases passed.")

    F, L, u, v = real_numerator(q * r, r, 1, 1, q, (1 - q) * l)
    zero(L + 1 / (2 * r))
    zero(u / L - (t**2 + 1 - l - q * r**2))
    zero(v / L - (-(t**3) - (1 - l - 3 * q * r**2) * t + r * (l + q * r**2 * (1 + q))))
    root, R = remainder(F, L)
    print("Monic approximation:", root)
    scales = [5184 * q, 36 / r, 216, 3 / r]
    H0, H1, H2, H3 = [
        S.cancel(k * h).subs(r**2, w / q).cancel() for k, h in zip(scales, R)
    ]
    for h in (H0, H1, H2, H3):
        assert r not in h.free_symbols
        S.Poly(h, l, q, w, domain=S.ZZ)
    zero(H2 - (3 * l + 15 * w - 4) * ((3 * l + 3 * w - 4) ** 2 + 480 * w))
    zero(
        H3
        - (
            3 * l**2
            + 3 * l * q * w
            + 6 * l * w
            - 4 * l
            + 3 * q * w**2
            + 28 * q * w
            + 3 * w**2
            + 28 * w
        )
    )

    first = {l: S.Rational(4, 3) - 5 * w}
    zero(H3.subs(first) + 4 * w * ((3 * w - 8) * q - 12 * w - 4))
    P = 486 * w**5 + 81 * w**4 - 15012 * w**3 - 6624 * w**2 - 6720 * w + 128
    zero(
        H0.subs(first).subs(q, (12 * w + 4) / (3 * w - 8))
        + 1536 * w * P / (3 * w - 8) ** 2
    )

    def second(expr):
        return expr.subs(l, j + S.Rational(4, 3) - w).subs(w, -3 * j**2 / 160)

    zero(second(H3) + j * (3 * j * (3 * j + 32) * q - 128 * (3 * j + 5)) / 160)
    Q = 128 * (3 * j + 5) / (3 * j * (3 * j + 32))
    A = (
        729 * j**6
        + 618192 * j**5
        - 7931520 * j**4
        - 128286720 * j**3
        + 787415040 * j**2
        + 1592524800 * j
        - 52428800
    )
    B = (3 * j - 40) * (3 * j - 4) * (9 * j**2 + 480 * j + 640)
    zero(second(H0).subs(q, Q) + 9 * j**2 * A / (8000 * (3 * j + 32) ** 2))
    zero(second(H1).subs(q, Q) - j * B / (100 * (3 * j + 32)))
    assert S.gcd(A, B) == 1
    for f, v, p in [(P, w, 5), (A, j, 7)]:
        assert S.Poly(f, v).LC() % p
        values = [int(f.subs(v, i) % p) for i in range(p)]
        assert all(values)
        print("Residues modulo", p, values)
    print("Both branches excluded. The second pair also has gcd one.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
