import subprocess
from itertools import combinations, count, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "shared-splits"))
import bases as et
hard_instances = et.hard_instances
toy_class_examples = et.toy_class_examples

def find_lists(A, N, h):
    Q = [1<<j for j in range(N.bit_length()) if 2*(1<<j)<=N]
    ids = count(1)
    clauses = []
    slots = {q: [[next(ids) for u in range(q+1)] for a in range(h)] for q in Q}
    for group in slots.values():
        for slot in group:
            clauses.append(slot)
            clauses.extend([-x,-y] for x,y in combinations(slot,2))
    for i,j in combinations(Q,2):
        selectors = []
        for left,right in product(slots[i],slots[j]):
            flag = next(ids)
            selectors.append(flag)
            for u,bit in enumerate(left):
                partners = [vbit for v,vbit in enumerate(right)
                            if u+v in A and i+j-u-v in A]
                clauses.append([-flag,-bit,*partners])
        clauses.append(selectors)
    dimacs = [f"p cnf {next(ids)-1} {len(clauses)}"]
    dimacs.extend(" ".join(map(str,c))+" 0" for c in clauses)
    run = subprocess.run(["kissat","--quiet"], input="\n".join(dimacs)+"\n",
                         text=True, capture_output=True, timeout=120)
    if run.returncode == 20:
        return None
    assert run.returncode == 10, run.stderr
    model = {int(x) for line in run.stdout.splitlines() if line.startswith("v ")
             for x in line.split()[1:]}
    C = {q: {u for slot in slots[q] for u,bit in enumerate(slot) if bit in model} for q in Q}
    assert all(1<=len(c)<=h for c in C.values())
    assert all(any(u+v in A and i+j-u-v in A for u,v in product(C[i],C[j]))
               for i,j in combinations(Q,2))
    return C

for _, A, N, K in hard_instances():
    C = find_lists(set(A),N,2)
    print(N,C)
