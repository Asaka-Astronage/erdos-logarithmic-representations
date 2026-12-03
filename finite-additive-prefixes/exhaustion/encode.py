"""DIMACS for ordered two-sum coverage on [n0, N]."""
import argparse
from pathlib import Path


def encode(k, N, n0, mode, fix=""):
    variables = N + 1
    clauses = [(a+1 if bit == "1" else -a-1,)
               for a, bit in enumerate(fix, start=2)]

    def fresh():
        nonlocal variables
        variables += 1
        return variables

    def at_most(inputs, bound, diagonal=None):
        # One-way implications force s[j] when at least j+1 inputs have
        # been seen. Exact threshold values give an extending assignment.
        if len(inputs) < bound or (len(inputs) == bound and diagonal is None):
            return
        previous = []
        for x in inputs:
            if len(previous) == bound:
                overflow = (-previous[-1],) if previous else ()
                clauses.append((-x, *overflow))
            current = [fresh() for _ in range(min(bound, len(previous) + 1))]
            if current:
                clauses.append((-x, current[0]))
            for j, old in enumerate(previous):
                clauses.append((-old, current[j]))
                if j + 1 < len(current):
                    clauses.append((-x, -old, current[j+1]))
            previous = current
        if diagonal is not None:
            clauses.append((-diagonal, -previous[-1]))

    upper = 2*N if mode == "global" else N
    lower = 0 if mode == "global" else n0
    for n in range(lower, upper+1):
        terms = []
        for a in range(max(0, n-N), (n+1)//2):
            b = n-a
            y = fresh()
            clauses.extend([(-y, a+1), (-y, b+1), (y, -a-1, -b-1)])
            terms.append(y)
        diagonal = (n//2+1,) if n % 2 == 0 else ()
        if n0 <= n <= N:
            clauses.append((*terms, *diagonal))
        even_cap_diagonal = diagonal[0] if diagonal and k % 2 == 0 else None
        at_most(terms, k//2, even_cap_diagonal)
    yield f"p cnf {variables} {len(clauses)}\n"
    for clause in clauses:
        yield " ".join(map(str, (*clause, 0))) + "\n"


def arguments(parser):
    parser.add_argument("k", type=int)
    parser.add_argument("N", type=int)
    parser.add_argument("--n0", type=int, default=0)
    parser.add_argument("--fix", default="", help="membership bits for 2,3,...")
    parser.add_argument("--mode", choices=["global", "local"], default="global")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.k < 1 or not 0 <= args.n0 <= args.N:
        parser.error("require k >= 1 and 0 <= n0 <= N")
    if any(bit not in "01" for bit in args.fix) or len(args.fix) > max(0, args.N-1):
        parser.error("invalid --fix membership bits")
    with args.output.open("w") as file:
        file.writelines(encode(args.k, args.N, args.n0, args.mode, args.fix))
