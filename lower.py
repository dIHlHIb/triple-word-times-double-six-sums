"""Exhaustive size bound with copying and free signs."""
from exact import binary, symbolic_half, symbolic_rn, symbolic_term, sign
from functools import cache
from itertools import combinations_with_replacement


def model(p):
    """Return exact operations and verified probes. Use p=0 for the whole tail."""
    rows = []
    if p:
        rnd, half = binary(p)
        le = lambda a, b: a <= b
        D = 1 << p
        scale = 64 * D**4

        def term(c, n=0, d=1):
            assert (c * scale) % (d * D**n) == 0
            return c * scale // (d * D**n)

        def mul(a, b):
            assert a * b % scale == 0
            return a * b // scale
    else:
        rnd, half = symbolic_rn, symbolic_half
        le = lambda a, b: sign(b - a) >= 0
        term = symbolic_term
        mul = lambda a, b: a * b

    # term(c,n,d) represents c*u**n/d in either arithmetic.
    def row(xs, y):
        assert all(rnd(x) == x for x in (*xs, y))
        assert all(rnd(a + b) == a for a, b in zip(xs, xs[1:]))
        q = tuple(mul(x, y) for x in xs)
        t = q[0] + q[1] + q[2]
        assert le(term(0), t) and le(t, term(4))
        eps = (14 * abs(t)) // D**3 if p else term(1, 2, 128)
        assert not le(t, eps)
        start = tuple(w for a in q for w in (rnd(a), a - rnd(a)))
        rows.append((q, start, t, eps))

    y0 = term(2) - term(6, 1)
    row((term(3, 0, 2), -term(1, 1, 2) - term(3, 2),
         term(3, 2, 32) - term(1, 3, 8)), y0)
    if not p:
        row((term(1) + term(6, 1), term(1, 1, 8) + term(3, 2, 4),
             -term(13, 2, 128) - term(1, 3, 2)), y0)
        row((term(9, 0, 8), term(15, 1, 16), term(1, 2, 2) - term(1, 3)),
            term(15, 0, 8) + term(6, 1))
    else:
        with open('probes.txt') as f:
            # p A B C H encodes x=(A,B,C)*u**3/128 and y=2*H*u.
            for line in f:
                k, a, b, c, y = map(int, line.split())
                if k == p:
                    row(tuple(term(t, 3, 128) for t in (a, b, c)), term(2 * y, 1))
    return term, rnd, half, le, rows


def exclude(p):
    term, rnd, half, le, rows = model(p)
    q0, _, t0, tol = rows[0]
    high = term(3) - term(12, 1)
    mid = term(2, 1) - term(2, 2)
    low = abs(t0 - high - mid)
    zero_word = term(0)

    @cache
    def role(a):
        if le(abs(a - high), zero_word):
            return 1
        if le(abs(a - mid), zero_word):
            return 2
        if le(abs(a - low), tol):
            return 4
        return 0

    @cache
    def pair(a, b, f):
        s = rnd(a + b)
        return frozenset((abs(s),) if f else (abs(s), abs(a + b - s)))

    def moves(S):
        for a, b in combinations_with_replacement(S, 2):
            yield pair(a, b, False)
            yield pair(a, -b, False)
        for a in S:
            for b in q0:
                yield pair(a, b, True)
                yield pair(a, -b, True)

    @cache
    def mask(S):
        m = 0
        for a in S:
            m |= role(a)
        return m

    # Bit k is set when this single gate gives every role in subset k.
    def coverage(o):
        m = mask(o)
        return sum(1 << k for k in range(1, 8) if k & m == k)

    @cache
    def ordinary(a, b):
        return coverage(pair(a, b, False)) | coverage(pair(a, -b, False))

    @cache
    def fused(a):
        result = 0
        for b in q0:
            result |= coverage(pair(a, b, True)) | coverage(pair(a, -b, True))
        return result

    @cache
    def possible(S, d):
        """Necessary condition on the first probe alone, d gates left."""
        have = mask(S)
        if have == 7:
            return True
        if not d:
            return False
        if d == 1:
            if not have:
                return False
            # Bits 1, 2 and 4 are disjoint, so 7-have is the missing set.
            need = 1 << (7 - have)
            return (any(fused(a) & need for a in S) or
                    any(ordinary(a, b) & need for a, b in combinations_with_replacement(S, 2)))
        return any(possible(S | o, d - 1) for o in moves(S))

    @cache
    def valid(k, S):
        # Try both signs of the middle word. With either choice,
        # the better sign of c points along the remaining error.
        _, _, target, eps = rows[k]
        for a in S:
            ha = half(a)
            if not le(abs(target - a), ha + ha + eps):
                continue
            for b in S:
                if not le(b, ha):
                    continue
                hb = half(b)
                for rem in (abs(target - a - b), abs(target - a + b)):
                    if not le(rem, hb + eps):
                        continue
                    if any(le(c, hb) and le(abs(rem - c), eps) for c in S):
                        return True
        return False

    def normal(v):
        """The sign is shared by a column, never normalized row by row."""
        first = next((a for a in v if a), zero_word)
        return v if le(zero_word, first) else tuple(-a for a in v)

    @cache
    def outcomes(a, b, f):
        t = tuple(x + y for x, y in zip(a, b))
        s = tuple(map(rnd, t))
        if f:
            return frozenset([normal(s)])
        return frozenset([normal(s), normal(tuple(x - y for x, y in zip(t, s)))])

    zero = (term(0),) * len(rows)
    products = tuple(zip(*(r[0] for r in rows)))
    initial = frozenset(map(normal, zip(*(r[1] for r in rows)))) | {zero}

    def choices(W):
        # S(a,a) is legal, even when there is only one copy of a.
        for a, b in combinations_with_replacement(W, 2):
            yield a, b, False
        for a in W:
            for b in products:
                yield a, b, True

    counts = [0] * 6
    seen = set()

    def search(W, d):
        """Explore all extensions with at most d new gates, modulo whole columns."""
        S = frozenset(abs(v[0]) for v in W)
        if (d, W) in seen:
            return
        seen.add((d, W))
        counts[5 - d] += 1
        if mask(S) == 7 and all(valid(k, frozenset(abs(v[k]) for v in W))
                                for k in range(1, len(rows))):
            raise ValueError('survivor', p, d, W)
        if not d:
            return
        for a, b, f in choices(W):
            for t in [1, -1]:
                o = pair(a[0], b[0] if t > 0 else -b[0], f)
                if not possible(S | o, d - 1):
                    continue
                U = outcomes(a, b if t > 0 else tuple(-z for z in b), f)
                if not U <= W:
                    search(W | U, d - 1)

    # A positive control on the very same columns. Require the indicated
    # six gates to reach an accepted state, not just the projected roles.
    for fused_version in (False, True):
        W = initial

        def take(a, b, fused=False):
            nonlocal W
            assert normal(a) in W
            assert b in products if fused else normal(b) in W
            W = W | outcomes(a, b, fused)
            t = tuple(x + y for x, y in zip(a, b))
            h = tuple(map(rnd, t))
            return h, tuple(x - y for x, y in zip(t, h))

        p0, e0, p1, e1, p2, e2 = zip(*(r[1] for r in rows))
        B, F = take(e0, p1)
        G, _ = take(e1, products[2] if fused_version else p2, fused_version)
        c, _ = take(F, G)
        v, w = take(B, c)
        X, r = take(p0, v)
        Y, Z = take(r, w)
        if p == 8 and fused_version:
            # The five-gate example in Section 6, using the first probe.
            A = rnd(p0[0] + B[0])
            b = p0[0] + B[0] - A
            assert A == p0[0] == term(3) - term(8, 1)
            assert B[0] == b == -term(2, 1) and F[0] == -term(2, 2)
            assert G[0] == -term(191, 2, 256) and c[0] == -term(11, 2, 4)
            assert abs(rnd(b + c[0])) == half(A) + term(4, 2)
        assert mask(frozenset(abs(v[0]) for v in W)) == 7
        for k, (x, y, z) in enumerate(zip(X, Y, Z)):
            assert rnd(x + y) == x and rnd(y + z) == y
            assert le(abs(x + y + z - rows[k][2]), rows[k][3])
            assert valid(k, frozenset(abs(v[k]) for v in W))
    search(initial, 5)
    return len(rows), counts


if __name__ == '__main__':
    import sys
    for p in map(int, sys.argv[1:]):
        print(p, exclude(p), flush=True)
