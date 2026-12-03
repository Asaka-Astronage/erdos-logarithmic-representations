"""Finite near-bases with an ordered representation cap on all sums through 2X."""
import argparse
import itertools
import json
import math
import os
import random
import subprocess


def load_ok():
    if os.getloadavg()[0] > 18:
        raise SystemExit("One-minute load exceeds 18. No search started.")


def profile(points, x):
    points = sorted(points)
    counts = [0] * (2 * x + 1)
    for i, a in enumerate(points):
        for b in points[i:]:
            counts[a + b] += 1 if a == b else 2
    # All dyadic shells, all windows of ceil(sqrt(2^j)) consecutive integers.
    local = 0
    scale = 1
    while scale <= x:
        stop = min(2 * scale, x + 1)
        block = [a for a in points if scale <= a < stop]
        width = math.isqrt(scale - 1) + 1
        left = 0
        for right, a in enumerate(block):
            while a - block[left] >= width:
                left += 1
            local = max(local, right - left + 1)
        scale *= 2
    return dict(x=x, holes=counts[1:x + 1].count(0), peak=max(counts),
                local=local, size=len(points), points=points)


class Cnf:
    def __init__(self, variables):
        self.count = variables
        self.clauses = []

    def var(self):
        self.count += 1
        return self.count

    def at_most(self, values, limit):
        if len(values) <= limit:
            return
        if limit == 0:
            self.clauses.extend([[-v] for v in values])
            return
        # Prefix state j means at least j true input literals have occurred.
        prev = []
        for v in values:
            if len(prev) == limit:
                self.clauses.append([-v, -prev[-1]])
            curr = [self.var() for _ in range(min(limit, len(prev) + 1))]
            self.clauses.append([-v, curr[0]])
            for j, old in enumerate(prev):
                self.clauses.append([-old, curr[j]])
                if j + 1 < len(curr):
                    self.clauses.append([-v, -old, curr[j + 1]])
            prev = curr


def solve(x, k, holes, seconds, window, solver="kissat"):
    load_ok()
    cnf = Cnf(x + 1)
    exceptions = []
    for n in range(2 * x + 1):
        reps = []
        strict_pairs = []
        for a in range(max(0, n - x), n // 2 + 1):
            b = n - a
            if a == b:
                pair = a + 1
            else:
                pair = cnf.var()
                cnf.clauses.extend([[-pair, a + 1], [-pair, b + 1],
                                    [pair, -a - 1, -b - 1]])
                strict_pairs.append(pair)
            reps.append(pair)
        cnf.at_most(strict_pairs if k % 2 else reps, k // 2)
        if 1 <= n <= x:
            h = cnf.var()
            exceptions.append(h)
            cnf.clauses.append(reps + [h])
    cnf.at_most(exceptions, holes)
    if window:
        scale = 1
        while scale <= x:
            end = min(2 * scale, x + 1)
            width = math.isqrt(scale - 1) + 1
            for lo in range(scale, max(scale + 1, end - width + 1)):
                cnf.at_most(list(range(lo + 1, min(end, lo + width) + 1)), window)
            scale *= 2
    dimacs = f"p cnf {cnf.count} {len(cnf.clauses)}\n" + "".join(
        " ".join(map(str, row)) + " 0\n" for row in cnf.clauses)
    command = (["cadical", "-q", "-t", str(seconds)] if solver == "cadical"
               else ["kissat", "-q", f"--time={seconds}"])
    run = subprocess.run(command,
                         input=dimacs, text=True, capture_output=True)
    if run.returncode == 20:
        return "UNSAT", None
    if run.returncode == 0 and "UNKNOWN" in run.stdout:
        return "UNKNOWN", None
    if run.returncode != 10:
        raise RuntimeError((run.returncode, run.stdout[-500:], run.stderr[-500:]))
    assignment = {int(t) for line in run.stdout.splitlines() if line.startswith("v ")
                  for t in line[2:].split()}
    result = profile([a for a in range(x + 1) if a + 1 in assignment], x)
    assert result["peak"] <= k and result["holes"] <= holes
    assert not window or result["local"] <= window
    return "SAT", result


def optimize(x, k, seconds, window):
    lo, hi = -1, x
    witness = profile([], x)
    trials = []
    test = 0
    while hi > lo + 1:
        status, answer = solve(x, k, test, seconds, window)
        trials.append([test, status])
        if status == "UNKNOWN":
            break
        if answer is None:
            lo = test
        else:
            witness = answer
            hi = answer["holes"]
        test = (lo + hi) // 2
    return dict(k=k, window=window, lower=lo + 1, upper=hi, trials=trials, **witness)


def forbidden_by_window(points, x, limit):
    if not limit:
        return 0
    by_scale = {}
    for a in sorted(points):
        if a:
            scale = 1 << (a.bit_length() - 1)
            by_scale.setdefault(scale, []).append(a)
    forbidden = 0
    for scale, block in by_scale.items():
        width = math.isqrt(scale - 1) + 1
        end = min(2 * scale, x + 1)
        for first, last in zip(block, block[limit - 1:]):
            if last - first >= width:
                continue
            left = max(scale, last - width + 1)
            right = min(end, first + width)
            forbidden |= ((1 << (right - left)) - 1) << left
    return forbidden


def local_search(x, k, steps, seed, window=0):
    # Exact bitset score of a proposed insertion. Frontiers are unordered counts.
    rng = random.Random(seed)
    levels = [0] * (k // 2 + 1)  # levels[j] is the set of sums with at least j pairs.
    targets = (1 << (x + 1)) - 2
    pts = set()
    mask = 0
    best = None

    def remove(a):
        nonlocal mask
        hits = mask << a  # includes the diagonal exactly once
        for j in range(1, len(levels)):
            remaining = levels[j + 1] if j + 1 < len(levels) else 0
            levels[j] &= ~(hits & ~remaining)
        pts.remove(a)
        mask ^= 1 << a

    def insert(a, hits):
        nonlocal mask
        for j in range(len(levels) - 1, 1, -1):
            levels[j] |= hits & levels[j - 1]
        levels[1] |= hits
        pts.add(a)
        mask |= 1 << a

    for turn in range(steps):
        missing = targets & ~levels[1]
        holes = missing.bit_count()
        if best is None or holes < best[0]:
            best = holes, sorted(pts)
            if not holes:
                break
        if turn and turn % 129 == 0 and best and rng.random() < .45:
            pts.clear()
            mask = 0
            levels[:] = [0] * len(levels)
            for a in best[1]:
                insert(a, (mask << a) | (1 << (2 * a)))
            for a in rng.sample(sorted(pts), min(len(pts), 2 + len(pts) // 11)):
                remove(a)
            continue
        if x <= 192:
            candidates = list(range(x + 1))
            rng.shuffle(candidates)
        else:
            candidates = rng.sample(range(x + 1), min(x + 1, 144))
            # Try partners of an actually uncovered target.
            if pts:
                pos = rng.randrange(holes)
                low = missing
                if pos > holes // 2:
                    for _ in range(holes - pos - 1):
                        low ^= 1 << (low.bit_length() - 1)
                    n = low.bit_length() - 1
                else:
                    for _ in range(pos):
                        low &= low - 1
                    n = (low & -low).bit_length() - 1
                candidates.extend(n - a for a in pts if 0 <= n - a <= x)
        blocked = forbidden_by_window(pts, x, window)
        choice, score = None, -1
        for a in candidates:
            if a in pts or (blocked >> a) & 1:
                continue
            hits = (mask << a) | (1 << (2 * a))
            if hits & levels[-1]:
                continue
            gain = (missing & hits).bit_count()
            if gain == 0:
                continue
            merit = gain + rng.random() * (1 + .15 * gain)
            if merit > score:
                score, choice = merit, (a, hits)
        if choice is not None:
            insert(*choice)
        else:
            for a in rng.sample(sorted(pts), min(len(pts), rng.randint(1, max(2, len(pts) // 6)))):
                remove(a)
    after = (targets & ~levels[1]).bit_count()
    if after < best[0]:
        best = after, sorted(pts)
    result = profile(best[1], x)
    assert result["peak"] <= k and result["holes"] == best[0]
    assert not window or result["local"] <= window
    return dict(k=k, steps=steps, seed=seed, window=window, **result)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mode", choices=["sat", "local", "enumerate"])
    p.add_argument("x", type=int)
    p.add_argument("k", type=int)
    p.add_argument("--seconds", type=int, default=10)
    p.add_argument("--window", type=int, default=0)
    p.add_argument("--steps", type=int, default=2000)
    p.add_argument("--seed", type=int, default=9203)
    args = p.parse_args()
    if args.x < 1 or args.k < 2 or args.window < 0:
        p.error("X must be positive, K at least 2 and the window cap nonnegative.")
    if args.mode == "local" and args.k % 2:
        p.error("The bitset local search uses even caps. Use sat for an odd cap.")
    load_ok()
    if args.mode == "sat":
        out = optimize(args.x, args.k, args.seconds, args.window)
    elif args.mode == "local":
        out = local_search(args.x, args.k, args.steps, args.seed, args.window)
    else:
        assert args.x <= 18
        best = profile([], args.x)
        for size in range(1, args.x + 2):
            for a in itertools.combinations(range(args.x + 1), size):
                w = profile(a, args.x)
                if w["peak"] <= args.k and (not args.window or w["local"] <= args.window) and w["holes"] < best["holes"]:
                    best = w
        out = dict(k=args.k, window=args.window, **best)
    print(json.dumps(out))


if __name__ == "__main__":
    main()
