from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "shared-splits"))
import bases as et
import json
from itertools import combinations, product
lists = json.loads(Path(__file__).with_name("split-lists.json").read_text())
for _, points, N, _ in et.hard_instances():
    A = set(points)
    Q = [1<<j for j in range(N.bit_length()) if 2*(1<<j)<=N]
    slots = lists[str(N)]
    assert len(Q)==len(slots)
    for i,j in combinations(range(len(Q)),2):
        assert all(0<=u<=Q[i] for u in slots[i]) and all(0<=v<=Q[j] for v in slots[j])
        assert any(u+v in A and Q[i]+Q[j]-u-v in A for u,v in product(slots[i],slots[j]))
    print(N, "all pairs verified")
