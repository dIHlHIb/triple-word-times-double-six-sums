"""Binary nearest/even arithmetic with unbounded exponents."""
from functools import cache


def binary(p):
    def rnd(x):
        n = abs(x)
        k = n.bit_length() - p
        if k <= 0:
            return x
        q, r = divmod(n, 1 << k)
        q += (2 * r, q % 2) > (1 << k, 0)
        return (-q if x < 0 else q) << k

    # Flooring half an ulp is exact for comparisons to integer magnitudes.
    def half(x):
        return (1 << (abs(x).bit_length() - 1)) >> p if x else 0

    return rnd, half


# A polynomial is a tuple starting at degree zero, without trailing
# zeros. Coefficients are integers in units of 1/UNIT.
START = 18
UNIT = 1 << 32


class Poly(tuple):
    def __new__(cls, cs):
        cs = list(cs)
        while cs and cs[-1] == 0:
            cs.pop()
        return tuple.__new__(cls, cs)

    def __neg__(self):
        return Poly(map(int.__neg__, self))

    def __add__(self, other):
        n = min(len(self), len(other))
        return Poly(tuple(map(int.__add__, self, other)) + self[n:] + other[n:])

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        cs = [0] * (len(self) + len(other))
        for i, a in enumerate(self):
            for j, b in enumerate(other):
                cs[i + j] += a * b
        assert all(a % UNIT == 0 for a in cs)
        return Poly(a // UNIT for a in cs)

    def __abs__(self):
        return -self if sign(self) < 0 else self


@cache
def sign(x):
    if not x:
        return 0
    i = next(i for i, a in enumerate(x) if a)
    assert (abs(x[i]) << START) > sum(map(abs, x[i + 1:])), x
    return 1 if x[i] > 0 else -1


def mono(k, a):
    return Poly((0,) * k + (a,))


def symbolic_term(c, n=0, d=1):
    assert (c * UNIT) % d == 0
    return mono(n, c * UNIT // d)


@cache
def grid(x):
    """Leading degree and half-ulp coefficient of a positive polynomial."""
    i = next(j for j, h in enumerate(x) if h)
    h = 1 << (x[i].bit_length() - 1)
    if sign(x - mono(i, h)) < 0:
        assert h % 2 == 0
        h //= 2
    assert sign(x - mono(i, h)) >= 0 and sign(x - mono(i, 2 * h)) < 0
    return i, h


def symbolic_half(x):
    if not x:
        return x
    i, h = grid(abs(x))
    return mono(i + 1, h)


@cache
def symbolic_rn(x):
    if not x:
        return x
    if sign(x) < 0:
        return -symbolic_rn(-x)
    i, h = grid(x)
    # The leading term is an even number of ulps at every p >= START.
    assert (x[i] << START) % (4 * h) == 0
    q = x[i + 1] // (2 * h) if i + 1 < len(x) else 0
    base = mono(i, x[i])
    step = mono(i + 1, 2 * h)
    # Check both cell boundaries. A trial quotient using just x[i+1]
    # need not be the floor when there is a negative tail.
    r = x - base - mono(i + 1, q * 2 * h)
    if sign(r) < 0:
        q -= 1
        r += step
    assert sign(r) >= 0 and sign(r - step) < 0
    if (sign(r + r - step), q % 2) > (0, 0):
        q += 1
    result = base + mono(i + 1, q * 2 * h)
    # Extra numerical controls, not used to infer uniformity in p.
    for p in (START, 53):
        degree = max(len(x), len(result)) - 1

        def scaled(poly):
            return sum(a << (p * (degree - j)) for j, a in enumerate(poly))

        rnd, _ = binary(p)
        assert rnd(scaled(x)) == scaled(result)
    return result
