"""Integer check of mixed sums and of the fixed loss in the logarithmic cutoff."""
from collections import Counter
from math import isqrt
import json

past = []
for power in (1,4,16,64):
    M = 2**power
    first = isqrt(M)+1
    root = isqrt(M*M-1)
    step = max(1,(root-first)//220)
    block = [t*t+t%3 for t in range(first,root+1,step) if t*t+t%3 < M*M]
    if not block:
        block = [M]
    assert not past or max(past)**2 <= M
    mixed = Counter(a+b for a in past for b in block)
    assert max(mixed.values(),default=0) <= 1
    assert all(y-x>=isqrt(x) for x,y in zip(block,block[1:]))
    print(json.dumps(dict(log2_start=power,points=len(block),past=len(past),
                         mixed_targets=len(mixed),mixed_peak=max(mixed.values(),default=0))))
    past.extend(block)
