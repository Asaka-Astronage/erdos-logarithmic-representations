"""Check a SAT model directly or verify a DRAT proof for a regenerated CNF."""
import argparse
from collections import Counter
from itertools import zip_longest
from pathlib import Path
import subprocess
import sys

from encode import arguments, encode


def representations(elements):
    return Counter(a+b for a in elements for b in elements)


def verify_set(elements, k, N, n0, mode):
    if len(set(elements)) != len(elements) or any(not 0 <= a <= N for a in elements):
        raise ValueError("invalid set")
    counts = representations(elements)
    if any(counts[n] == 0 for n in range(n0, N+1)):
        raise ValueError("coverage failure")
    lo, hi = (0, 2*N) if mode == "global" else (n0, N)
    if any(counts[n] > k for n in range(lo, hi+1)):
        raise ValueError("cap failure")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("log", type=Path)
    parser.add_argument("--proof", type=Path)
    parser.add_argument("--checker", default="drat-trim",
                        help="DRAT checker executable or python for the ASCII checker")
    args = parser.parse_args()
    if args.k < 1 or not 0 <= args.n0 <= args.N:
        parser.error("require k >= 1 and 0 <= n0 <= N")
    if any(bit not in "01" for bit in args.fix) or len(args.fix) > max(0, args.N-1):
        parser.error("invalid --fix membership bits")
    with args.cnf.open() as file:
        expected = encode(args.k, args.N, args.n0, args.mode, args.fix)
        if any(actual != generated for actual, generated in zip_longest(file, expected)):
            raise SystemExit("CNF differs from regenerated instance")
    log = args.log.read_text().splitlines()
    statuses = [line.split()[1:] for line in log if line.startswith("s ")]
    if statuses == [["SATISFIABLE"]]:
        literals = {int(x) for line in log if line.startswith("v ") for x in line.split()[1:]}
        if any((v in literals) == (-v in literals) for v in range(1, args.N+2)):
            raise SystemExit("model lacks consistent membership assignment")
        elements = [v-1 for v in range(1, args.N+2) if v in literals]
        verify_set(elements, args.k, args.N, args.n0, args.mode)
        if any((a in elements) != (bit == "1")
               for a, bit in enumerate(args.fix, start=2)):
            raise SystemExit("model violates --fix")
        print("SAT verified:", elements)
    elif statuses == [["UNSATISFIABLE"]] and args.proof:
        if args.checker == "python":
            command = [sys.executable, str(Path(__file__).with_name("check_drat.py"))]
        else:
            command = [args.checker]
        check = subprocess.run([*command, str(args.cnf), str(args.proof)],
                               text=True, stdout=subprocess.PIPE)
        print(check.stdout, end="")
        if check.returncode != 0 or "s VERIFIED" not in check.stdout.splitlines():
            raise SystemExit("DRAT verification failed")
        print("UNSAT verified")
    else:
        raise SystemExit("inconclusive or missing UNSAT proof")
