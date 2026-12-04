"""Verify every finite row. Supply the compiled enumerate.cpp to certify all equalities."""
from collections import Counter
from pathlib import Path
import json
import subprocess
import sys

def run_length(a, b):
    carries = ((a ^ b) ^ (a + b)) >> 1
    run = 0
    while carries:
        carries &= carries << 1
        run += 1
    return run

def check(row, executable):
    cap, end, points = row['K'], row['L'], row['A']
    limit = -1 if row['s'] == 'inf' else int(row['s'])
    weight = row.get('p', -1)
    assert sorted(set(points)) == points and points[0] == 0 and points[-1] <= end
    count = Counter(a+b for a in points for b in points)
    assert max(count.values()) <= cap
    covered = {a+b for a in points for b in points if limit < 0 or run_length(a,b) <= limit
               or (weight >= 0 and (a+b).bit_count() > weight)}
    assert all(n in covered for n in range(end+1))
    if executable and row['rel'] == '=':
        def census(N):
            return int(subprocess.check_output([executable, str(cap), str(N), str(limit), str(weight)]))
        solutions = census(end)
        assert solutions >= 1 and census(end+1) == 0
        print(cap, weight, limit, end, "solutions:", solutions, "successor: 0", flush=True)
    else:
        print(cap, weight, limit, end, "witness verified", flush=True)

if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    for row in data:
        check(row, sys.argv[1] if len(sys.argv) > 1 else None)
