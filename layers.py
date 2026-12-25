"""Independent bounds for consuming wires. An idle wire stays available."""
from functools import cache
from itertools import combinations

from lower import model


def depth(p):
    term, rnd, _, le, rows = model(p)
    q, words, target, eps = rows[0]
    X = term(3) - term(12, 1)
    Y = term(2, 1) - term(2, 2)
    Z = target - X - Y

    def passes(W):
        return (any(le(abs(a - X), term(0)) for a in W)
                and any(le(abs(b - Y), term(0)) for b in W)
                and any(le(abs(z - Z), eps) for z in W))

    def split(a, b):
        s = rnd(a + b)
        return s, a + b - s

    @cache
    def layer(W):
        """Every partial matching. Recurse only on still-unmatched inputs."""
        if not W:
            return {()}
        a = W[0]
        out = {tuple(sorted((a,) + r)) for r in layer(W[1:])}
        for i in range(1, len(W)):
            pair = split(a, W[i])
            for r in layer(W[1:i] + W[i+1:]):
                out.add(tuple(sorted(pair + r)))
        return out

    def one_gate(W):
        for i, j in combinations(range(len(W)), 2):
            rest = W[:i] + W[i+1:j] + W[j+1:]
            yield tuple(sorted(rest + split(W[i], W[j])))

    for root in (words, words[:4] + (q[2],)):
        # In the second root even a fused gate may keep its formal residual.
        # Here q[2] need not be a float. All subsequent sums remain exact
        # before their high word is rounded.
        states = {tuple(sorted(root))}
        assert not passes(root)
        for count in range(1, 7):
            states = {new for W in states for new in one_gate(W)}
            assert any(map(passes, states)) == (count == 6)

        states = {tuple(sorted(root))}
        sizes = []
        for level in range(1, 6):
            states = {new for W in states for new in layer(W)}
            sizes.append(len(states))
            assert any(map(passes, states)) == (level == 5)
        yield sizes
