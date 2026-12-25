"""Run from the package directory with Python 3.10 or later."""
import gc
from exact import START
from lower import exclude
from layers import depth
from upper import attack


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled (no -O or PYTHONOPTIMIZE).")
    print("Testing the quick sums: p, variants checked, high-word moves,")
    print("calls with 0 < |first| < |second|")
    for p in (6, 7, 8, 11, 24, 53, 113):
        print(p, *attack(p), flush=True)
    print("p, probes, distinct joint states at lengths 0 to 5")
    for p in [*range(8, START), 0]:
        n, counts = exclude(p)
        print(p or f">={START}", n, *counts, flush=True)
        states = list(depth(p))
        assert states == [[4, 10, 28, 62, 94], [4, 7, 15, 28, 45]]
        gc.collect()
    print("Wire states after each of 1 through 5 layers (all precisions)")
    print("split", *states[0])
    print("fused", *states[1])
    print("PASS: size <= 5 and wire depth <= 4 excluded. Controls passed.")


if __name__ == "__main__":
    main()
