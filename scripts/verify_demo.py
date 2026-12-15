"""DEMO-00. Replace sides(), the domain and the comparison for a new conjecture."""
import argparse
import itertools
import sys

try:
    import numpy as np
    import sympy as sp
except ImportError as exc:
    sys.exit(f"{exc}\nInstall dependencies: \"{sys.executable}\" -m pip install sympy numpy")


def sides(x, y):
    # Keep the formula common to symbolic expressions and exact integers.
    return (x + y) ** 2 + (x - y) ** 2, 2 * (x ** 2 + y ** 2)


def cases(rng, samples):
    yield from itertools.product(range(-5, 6), repeat=2)
    huge = 10 ** 100
    yield from itertools.product((0, 1, -1, huge, -huge, huge - 1), repeat=2)
    for a, b in rng.integers(-10**12, 10**12, size=(samples, 2)):
        # Convert before squaring to avoid fixed-width NumPy overflow.
        x, y = int(a), int(b)
        yield x, y
        yield x, -x + y % 3 - 1
        yield x * huge, y % 3 - 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=20261214)
    parser.add_argument("--samples", type=int, default=1000)
    args = parser.parse_args()
    if args.samples < 1 or args.seed < 0:
        parser.error("samples must be positive and seed nonnegative")

    print(f"SymPy {sp.__version__}, NumPy {np.__version__}, seed={args.seed}")
    lhs, rhs = sides(*sp.symbols("x y", real=True))
    residual = sp.simplify(lhs - rhs)
    print(f"Symbolic residual: {residual}")
    rng = np.random.default_rng(args.seed)
    for count, (x, y) in enumerate(cases(rng, args.samples), start=1):
        lhs, rhs = sides(x, y)
        if lhs != rhs:
            sys.exit(f"COUNTEREXAMPLE #{count}: {x=}, {y=}, {lhs=}, {rhs=}, "
                     f"seed={args.seed}. Record in docs/01_candidates.md and stop.")
    if residual != 0:
        sys.exit("Symbolic check inconclusive. Review the formula before formalization.")
    print(f"PASS: {count} exact integer cases. Sampling alone is not a proof.")


if __name__ == "__main__":
    main()
