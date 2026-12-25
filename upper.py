"""Finite attacks on the proof, using exact products on an integer grid."""
from random import Random
from exact import binary


def attack(p):
    D = 1 << p
    rn, half = binary(p)
    # Use integers big enough that all sampled factors and their
    # half ulps are integral, including for widely separated limbs.
    scale = 1 << (6 * p + 12)
    rng = Random(178 + p)
    total = moved = unordered = 0

    def quick(a, b):
        nonlocal unordered
        s = rn(a + b)
        e = rn(b - rn(s - a))
        assert s + e == a + b and rn(s + e) == s
        if abs(a) < abs(b) and a:
            unordered += 1
            assert a % (2 * half(b)) == 0
        return s, e

    def check(x, b, d, y):
        nonlocal moved, total
        assert all(rn(a) == a for a in (x, b, d, y))
        assert abs(b) <= half(x) and abs(d) <= half(b)
        P, L, M = x * y, b * y, d * y
        T = P + L + M
        A = rn(P)
        a = rn(L)
        E = P - A
        e = L - a
        assert rn(E) == E and rn(e) == e
        B, F = quick(E, a)
        for fused in (True, False):
            G = rn(e + (M if fused else rn(M)))
            c = rn(F + G)
            v, w = quick(B, c)
            X, r = quick(A, v)
            Y, Z = quick(r, w)
            assert rn(X + Y) == X and rn(Y + Z) == Y
            C = 6 if fused else 7
            assert abs(X + Y + Z - T) * D**3 <= C * scale**2
            assert abs(X + Y + Z - T) * D * (D * D - D - 1) <= C * abs(T)
            assert not r or abs(r) >= abs(w)
            if v:
                gap = 2 * half(A)
                if abs(A) & (abs(A) - 1) == 0 and v * A < 0:
                    gap //= 2
                assert 2 * abs(v) < 3 * gap
                nxt = abs(A) - gap
                if v * A < 0 and not nxt & (nxt - 1):
                    assert 4 * abs(v) < 5 * gap
            moved += X != A
            total += 1

    def low(a):
        h = half(a)
        direction = rng.choice((-1, 1))
        magnitude = h * rng.randrange(D // 2, D + 1) // D
        return direction * (magnitude >> rng.choice((0, 1, p, 2 * p)))

    def leading():
        return scale * rng.randrange(D // 2, D) // (D // 2)

    if p <= 7:
        for i in range(D // 2, D):
            for j in range(D // 2, D):
                x, y = scale * i // (D // 2), scale * j // (D // 2)
                h = half(x)
                near = h * (D - 1) // D
                for b in (h, -h, near, -near, low(x)):
                    for d in (-half(b), half(b), low(b)):
                        check(x, b, d, y)
    for i in range(1400):
        x = leading() * rng.choice((-1, 1))
        y = leading() * rng.choice((-1, 1))
        b = low(x)
        check(x, b, low(b), y)
    check(scale, 0, 0, 0)
    check(0, 0, 0, scale)
    if p >= 8:
        check(3 * scale // 2, -scale // (2 * D) - 3 * scale // D**2,
              3 * scale // (32 * D**2) - scale // (8 * D**3), 2 * scale - 6 * scale // D)
    return total, moved, unordered


if __name__ == '__main__':
    for p in (6, 7, 8, 11, 24, 53, 113):
        print(p, attack(p))
