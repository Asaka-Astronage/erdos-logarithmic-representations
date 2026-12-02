#!/usr/bin/env python3
"""Flatten GE5 (K=3) conditional branch files into one primitive cubic certificate."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from math import gcd, lcm
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile

import numpy as np


def require(test, message):
    if not test:
        raise ValueError(message)


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key {key}")
        result[key] = value
    return result


def decode(text):
    return json.loads(text, object_pairs_hook=unique_keys)


def integer(x):
    return type(x) is int


def index(x, n):
    return integer(x) and 1 <= x <= n


def bit(i):
    return 1 << (i - 1)


def add(poly, mask, amount):
    poly[mask] += amount
    if poly[mask] == 0:
        del poly[mask]


def add_event(poly, mask, value, weight):
    """Expand the indicator of (x & mask) == value in square-free monomials."""
    zeros = mask ^ value
    subset = zeros
    while True:
        add(poly, value | subset, -weight if subset.bit_count() % 2 else weight)
        if not subset:
            break
        subset = (subset - 1) & zeros


def schur_pairs(s):
    return [(bit(a), bit(s - a)) for a in range(1, (s + 1) // 2)]


def branch_atoms(m, n, j, b, fixed):
    """Prefix enumeration. Only Schur triples and assigned bits persist to the next row."""
    assigned = dict(fixed)
    assigned[j] = b
    masks = np.array([0], dtype=np.int64 if n <= 63 else object)
    pools = {}
    for s in range(1, n + 1):
        pairs = schur_pairs(s)
        if assigned.get(s) != 0:
            keep = np.ones(len(masks), dtype=bool)
            for left, right in pairs:
                keep &= (masks & (left | right)) != (left | right)
            with_s = masks[keep] | bit(s)
            masks = with_s if assigned.get(s) == 1 else np.concatenate((masks, with_s))
        if s < j:
            continue
        # Zero belongs to A, so (0,s) contributes two ordered representations.
        count = 2 * ((masks & bit(s)) != 0).astype(np.int64)
        for left, right in pairs:
            count += 2 * ((masks & (left | right)) == (left | right))
        if s % 2 == 0:
            count += (masks & bit(s // 2)) != 0
        pools[s] = masks[(count >= int(s >= m)) & (count <= 3)]
    return pools


def minimum(poly, atoms):
    budget = sum(map(abs, poly.values()))
    scores = np.zeros(len(atoms), dtype=np.int64 if budget < 2**63 else object)
    for mask, weight in poly.items():
        scores[(atoms & mask) == mask] += weight
    return int(scores.min())


def coefficient_sums(rows):
    total = Counter()
    for poly in rows.values():
        total.update(poly)
    return total


def conditional_rows(doc, pools):
    """Check the branch and undo support propagation in reverse order."""
    history = []
    for source, mask, value in doc['steps']:
        require(integer(source) and source in pools and integer(mask) and mask > 0
                and 1 <= mask.bit_count() <= 2 and mask.bit_length() <= source
                and integer(value) and value >= 0 and (value & mask) == value,
                f"invalid support step {(source, mask, value)}")
        require(not ((pools[source] & mask) == value).any(),
                f"row {source} contains the allegedly absent event {(mask, value)}")
        for t, atoms in pools.items():
            if t == source or t < mask.bit_length():
                continue
            removed = (atoms & mask) == value
            if removed.any():
                history.append((source, mask, value, t, atoms[removed]))
                pools[t] = atoms[~removed]

    q = {s: Counter() for s in pools}
    require(('empty' in doc) != ('dual' in doc), "branch needs exactly one of empty and dual")
    if 'empty' in doc:
        t = doc['empty']
        require(integer(t) and t in pools and not len(pools[t]), f"invalid empty row {t}")
        q[t][0] = -1
    else:
        seen = set()
        for s, row in doc['dual']:
            require(integer(s) and s in q and s not in seen, f"invalid dual row {s}")
            seen.add(s)
            for key, w in row.items():
                c = int(key)
                require(str(c) == key and c >= 0 and c.bit_length() <= s
                        and c.bit_count() <= 2 and integer(w), f"invalid dual term in row {s}")
                if w:
                    q[s][c] = w
            require(not len(pools[s]) or minimum(q[s], pools[s]) >= 0, f"negative dual row {s}")
    total = coefficient_sums(q)
    den = -total.pop(0, 0)
    require(den > 0 and not any(total.values()), "conditional dual fails coefficient identity")

    for source, mask, value, t, atoms in reversed(history):
        delta = max(0, -minimum(q[t], atoms))
        if delta:
            add_event(q[t], mask, value, delta)
            add_event(q[source], mask, value, -delta)
    return q, den


@dataclass
class Proof:
    # All rows are nonnegative on original atoms. Their sum is -den times the excluded event.
    rows: dict
    den: int


def add_rows(target, source, factor):
    for s, poly in source.items():
        for c, w in poly.items():
            add(target[s], c, factor * w)


def primitive(rows, den):
    divisor = den
    for poly in rows.values():
        for w in poly.values():
            divisor = gcd(divisor, w)
    if divisor > 1:
        for poly in rows.values():
            for c in poly:
                poly[c] //= divisor
    return Proof(rows, den // divisor)


def lift(doc, proofs):
    m, n, j, b = (doc[k] for k in ('m', 'n', 'j', 'b'))
    fixed = doc.get('fixed', [])
    q, den = conditional_rows(doc, branch_atoms(m, n, j, b, fixed))
    rows = {s: Counter() for s in range(1, n + 1)}
    debts = Counter()
    for s, poly in q.items():
        for c, w in poly.items():
            if b == 0:
                add(rows[s], c, w)
            add(rows[s], c | bit(j), w if b else -w)
        bound = sum(map(abs, poly.values()))
        if not bound:
            continue
        for i, v in fixed:
            if i <= s:
                # Penalize the violating literal. For fixed x_i=1 this is 1-x_i.
                add_event(rows[s], bit(i), 0 if v else bit(i), bound)
                debts[(i, 1 - v)] += bound
        for k in range(3, s):
            for left, right in schur_pairs(k):
                triple = left | right | bit(k)
                add(rows[s], triple, bound)
                add(rows[k], triple, -bound)

    # Discharge each penalty with a previous proof summing to -den_i * indicator.
    scale = lcm(*(proofs[key].den // gcd(proofs[key].den, w) for key, w in debts.items()))
    if scale != 1:
        for poly in rows.values():
            for c in poly:
                poly[c] *= scale
    for key, w in debts.items():
        prior = proofs[key]
        add_rows(rows, prior.rows, (scale * w) // prior.den)
    result = primitive(rows, den * scale)
    identity = Counter()
    add_event(identity, bit(j), bit(j) if b else 0, -result.den)
    require(coefficient_sums(rows) == identity, f"lifted branch x{j}={b} fails its literal identity")
    return result


def load_chain(m, n, files, expected=None):
    require(integer(m) and m >= 1 and integer(n) and n >= 1, "M and N must be positive")
    docs = []
    excluded = set()
    closed = False
    for pos, path in enumerate(files):
        require(not closed, "extra branch after both values were excluded")
        doc = decode(path.read_text())
        j, b = doc['j'], doc['b']
        require(integer(doc['m']) and integer(doc['n']) and (doc['m'], doc['n']) == (m, n)
                and index(j, n) and integer(b) and b in (0, 1), f"wrong branch header in {path}")
        fixed = doc.get('fixed', [])
        indices = {j}
        for i, v in fixed:
            require(index(i, n) and i not in indices and integer(v) and v in (0, 1),
                    f"invalid fixed literal {(i, v)} in {path}")
            require((i, 1 - v) in excluded, f"no earlier proof for fixed x{i}={v} in {path}")
            indices.add(i)
        if expected is not None:
            tag = (j, b, tuple(i if v else -i for i, v in fixed))
            require(tag == expected[pos], f"branch header disagrees with progress in {path}")
        require((j, b) not in excluded, f"duplicate exclusion x{j}={b}")
        closed = (j, 1 - b) in excluded
        excluded.add((j, b))
        docs.append(doc)
    require(closed, "incomplete branch chain: no variable has both values excluded")
    return docs


def flatten(m, n, files, expected=None):
    docs = load_chain(m, n, files, expected)
    proofs = {}
    for doc in docs:
        proofs[doc['j'], doc['b']] = lift(doc, proofs)
    j = docs[-1]['j']
    p, q = proofs[j, 0], proofs[j, 1]
    rows = {s: Counter() for s in range(1, n + 1)}
    den = lcm(p.den, q.den)
    add_rows(rows, p.rows, den // p.den)
    add_rows(rows, q.rows, den // q.den)
    final = primitive(rows, den)
    return {s: sorted(poly.items()) for s, poly in final.rows.items() if poly}


def record_tags(rec):
    require(rec.get('kind') == 'oracle' and rec.get('outcome') == 'refuted',
            f"need a refuted oracle record (outcome={rec.get('outcome')!r})")
    n = rec['N']
    calls = rec['calls']
    require(integer(n) and n >= 1 and isinstance(calls, list) and len(calls) % 2 == 0,
            "invalid endpoint or incomplete pairs of calls")
    fixed, tags = [], []
    prev = 0
    closed = False
    for pos in range(0, len(calls), 2):
        first, second = calls[pos:pos + 2]
        j = first['j']
        require(not closed and index(j, n) and prev < j and integer(second['j']) and second['j'] == j
                and all(integer(c['b']) and type(c['refuted']) is bool for c in (first, second))
                and {first['b'], second['b']} == {0, 1}, f"invalid call pair at {pos}")
        prev = j
        successes = [c['b'] for c in (first, second) if c['refuted']]
        tags.extend((j, b, tuple(fixed)) for b in successes)
        if len(successes) == 2:
            closed = True
        elif successes:
            fixed.append(-j if successes[0] == 1 else j)
    require(closed and integer(rec['at_j']) and rec['at_j'] == prev
            and all(integer(i) for i in rec['fixed']) and rec['fixed'] == fixed,
            "progress fixed/at_j disagrees with the successful calls")
    return tags


def read_records(path):
    records = []
    for line in path.read_text().splitlines(keepends=True):
        if line.strip():
            try:
                records.append(decode(line))
            except json.JSONDecodeError:
                # A running sweep can be partway through appending its last record.
                if path.name != 'progress.jsonl' or line.endswith('\n'):
                    raise
    return records


def raw_task(rec):
    cwd = Path.cwd()
    for here in (cwd, cwd.parent):
        log = here / 'progress.jsonl'
        if here.name.startswith('M') and here.name[1:].isdigit() and log.is_file() and rec in read_records(log):
            return here
    tasks = Path(__file__).resolve().parent.parent.parent / 'compute/longrun/et_ge5_tri/tasks'
    matches = [p.parent for p in tasks.glob('M*/progress.jsonl') if rec in read_records(p)]
    require(len(matches) == 1, "raw record has no unique M context; supply --task-dir tasks/Mxx")
    return matches[0]


def resolve_inputs(args):
    inputs = args.inputs
    if len(inputs) > 1:
        require(args.n is None and args.task_dir is None, "explicit mode takes M N BRANCH...")
        require(len(inputs) >= 3, "explicit mode needs at least one branch file")
        return int(inputs[0]), int(inputs[1]), list(map(Path, inputs[2:])), None
    source = inputs[0]
    task = args.task_dir
    if source == '-' or source.lstrip().startswith('{'):
        rec = decode(sys.stdin.read() if source == '-' else source)
    else:
        path = Path(source)
        matching = [r for r in read_records(path) if r.get('kind') == 'oracle'
                    and (args.n is None or r['N'] == args.n)]
        require(len(matching) == 1, "select exactly one oracle record with --N")
        rec = matching[0]
        parent = path.parent.resolve()
        if task is None and parent.name.startswith('M') and parent.name[1:].isdigit():
            task = parent
    tags = record_tags(rec)
    n = rec['N']
    require(args.n is None or args.n == n, "record endpoint differs from --N")
    if task is None:
        task = raw_task(rec)
    task = task.resolve()
    require(task.name.startswith('M') and task.name[1:].isdigit(), "--task-dir must be an Mxx directory")
    m = int(task.name[1:])
    require('M' not in rec or (integer(rec['M']) and rec['M'] == m), "record M differs from task directory")
    files = [task / f'N{n:02}' / ('branch_' + '_'.join(map(str, (m, n, j, b, *fixed))) + '.json')
             for j, b, fixed in tags]
    return m, n, files, tags


def main():
    cli = argparse.ArgumentParser(description=__doc__, epilog=(
        "Inputs: M N BRANCH... | progress.jsonl --N N | 'JSON record' | - (one record on stdin)."))
    cli.add_argument('inputs', nargs='+', metavar='INPUT')
    cli.add_argument('--task-dir', type=Path, help='tasks/Mxx for a raw or copied record')
    cli.add_argument('--N', dest='n', type=int, help='endpoint to select from progress.jsonl')
    cli.add_argument('-o', '--output', type=Path, help='atomic output file (default: stdout)')
    args = cli.parse_args()
    try:
        m, n, files, tags = resolve_inputs(args)
        cert = flatten(m, n, files, tags)
        payload = json.dumps(cert, separators=(',', ':')) + '\n'
        if args.output is None:
            sys.stdout.write(payload)
        else:
            tmp = NamedTemporaryFile('w', dir=args.output.parent, delete=False)
            try:
                with tmp:
                    tmp.write(payload)
                Path(tmp.name).replace(args.output)
            finally:
                Path(tmp.name).unlink(missing_ok=True)
    except (OSError, ValueError, TypeError, KeyError, AttributeError) as e:
        cli.exit(1, f"flatten_any: {e}\n")


if __name__ == '__main__':
    main()
