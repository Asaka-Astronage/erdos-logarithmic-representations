"""Exact one-step extensions of the N=259 isolated witness with fixed prefixes."""
import json
import subprocess
import tempfile
from pathlib import Path
from boundary_sat import solve_cnf
from extend import child, unpack
from isolated_search import isolated
from sat import encode, validate


T = 258
LOW = T // 8
E = Path('evidence')


def search(a, b, prefix, need_isolated):
    state = (0, 0, (0, 0), (0,) * 3, (0,) * 3)
    for t in range(prefix + 1):
        state = child(state, t, (t in a) + 2 * (t in b))
        assert state is not None
    entered = 0

    def visit(t, st):
        nonlocal entered
        entered += 1
        if t > T:
            if need_isolated and any((isolated(side, 2) >> LOW).bit_count() < 2 for side in st[:2]):
                return None
            return [unpack(side) for side in st[:2]]
        for membership in range(4):
            next_state = child(st, t, membership)
            if next_state is not None:
                witness = visit(t + 1, next_state)
                if witness is not None:
                    return witness
        return None

    witness = visit(prefix + 1, state)
    return entered, witness


def sat_with_prefix(a, b, prefix, need_isolated, decode=False):
    f, x, y = encode(2, 3, -1, T, 0, 'global', True)
    for side, fixed in ((x, a), (y, b)):
        for i in range(prefix + 1):
            f.add(side[i] if i in fixed else -side[i])
        if need_isolated:
            seen = f.var()
            f.add(-seen)
            second = []
            for i in range(LOW, T + 1):
                isolated_point = f.var()
                f.add(-isolated_point, side[i])
                for j in range(max(0, i - 2), min(T, i + 2) + 1):
                    if i != j:
                        f.add(-isolated_point, -side[j])
                second.append(f.pair(seen, isolated_point))
                new_seen = f.var()
                f.add(-seen, new_seen)
                f.add(-isolated_point, new_seen)
                f.add(-new_seen, seen, isolated_point)
                seen = new_seen
            f.add(*second)
    if not decode:
        return solve_cnf(f)
    with tempfile.TemporaryDirectory(dir='.') as tmp:
        path = Path(tmp) / 'suffix.cnf'
        f.write(path)
        proc = subprocess.run(['cadical', '-q', '--modelalllits=true', '-t', '120', str(path)],
                              capture_output=True, text=True)
    status = {0: 'UNKNOWN', 10: 'SAT', 20: 'UNSAT'}[proc.returncode]
    witness = None
    if status == 'SAT':
        model = {int(token) for line in proc.stdout.splitlines() if line.startswith('v ')
                 for token in line.split()[1:]}
        assert all(any(lit in model for lit in clause) for clause in f.clauses)
        witness = [[i for i, var in enumerate(side) if var in model] for side in (x, y)]
        validate(*witness, 2, 3, -1, T, 0, 'global', True)
        assert all({i for i in w if i <= prefix} == {i for i in fixed if i <= prefix}
                   for w, fixed in zip(witness, (a, b), strict=True))
        if need_isolated:
            assert all(sum(i >= LOW and all(i == j or abs(i - j) > 2 for j in w) for i in w) >= 2
                       for w in witness)
    return status, witness


def main():
    base = json.loads((E / 'isolated_2_3_2.json').read_text())
    a, b = set(base['A']), set(base['B'])
    records = []
    for prefix, need_isolated in ((250, False), (249, False), (70, True)):
        nodes, witness = search(a, b, prefix, need_isolated)
        status = sat_with_prefix(a, b, prefix, need_isolated)
        assert status == ('SAT' if witness is not None else 'UNSAT')
        if witness is not None:
            validate(*witness, 2, 3, -1, T, 0, 'global', True)
        records.append(dict(prefix=prefix, require_isolated=need_isolated, T=T, nodes=nodes,
                            sat=status, witness=witness))
        print(prefix, need_isolated, nodes, status, flush=True)
    (E / 'suffix_audit.json').write_text(json.dumps(records, indent=2) + '\n')


def native_check(base, lo, hi):
    raw = '\n'.join(' '.join(map(str, [len(base[c]), *base[c]])) for c in 'AB')
    native = []
    for prefix in (lo, hi):
        cmd = ['./suffix_check', str(T), str(prefix), '2', str(LOW)]
        r = json.loads(subprocess.check_output(cmd, input=raw, text=True))
        assert r['status'] == ('SAT' if prefix == lo else 'UNSAT')
        native.append(dict(prefix=prefix, **r))
    return native


def locate_boundary():
    base = json.loads((E / 'isolated_2_3_2.json').read_text())
    a, b = set(base['A']), set(base['B'])
    rows = []
    def test(prefix):
        status, witness = sat_with_prefix(a, b, prefix, True, decode=True)
        rows.append(dict(prefix=prefix, status=status, witness=witness))
        print(prefix, status, flush=True)
        if status == 'UNKNOWN':
            raise RuntimeError(f'undecided prefix {prefix}')
        return status
    lo, hi = 40, 55
    assert test(lo) == 'SAT' and test(hi) == 'UNSAT'
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if test(mid) == 'SAT':
            lo = mid
        else:
            hi = mid
    native = native_check(base, lo, hi)
    (E / 'suffix_boundary.json').write_text(json.dumps(dict(last_sat=lo, first_unsat=hi,
                                                             tests=rows, native=native), indent=2) + '\n')


if __name__ == '__main__':
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--locate', action='store_true')
    if cli.parse_args().locate:
        locate_boundary()
    else:
        main()
