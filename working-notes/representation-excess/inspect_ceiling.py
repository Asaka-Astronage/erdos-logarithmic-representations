"""For a fixed stopped history, enumerate all one-insertion repairs at first overflow."""
from collections import Counter
import numpy as np
from run_greedy import DATA, LIMIT
from analyze_greedy import table

def first_overflow(name, ceiling=12):
    seq=np.loadtxt(DATA/(name+".tsv"),skiprows=1,dtype=np.int32)
    items=seq[:,1].copy()
    r=np.zeros(2*LIMIT+1,dtype=np.int32)
    for i,(gap,a) in enumerate(seq):
        old=items[:i]
        sums=np.append(old+a,2*a)
        if np.max(r[sums])>=ceiling:
            candidates=gap-old
            half=not gap%2
            if half: candidates=np.append(candidates,gap//2)
            assert len(set(candidates))==len(candidates)
            outcomes=[Counter(),Counter(),Counter()]
            for b in candidates:
                landing=np.append(old+b,2*b)
                for counter, bound in zip(outcomes,(2*LIMIT,LIMIT,gap)):
                    counter[1+int(np.max(r[landing[landing<=bound]]))]+=1
            selected=','.join(map(str,sums[r[sums]>=ceiling]))
            return dict(method=name,ceiling=ceiling,gap=int(gap),prior_m=i,chosen=int(a),
                candidate_count=len(candidates),diagonal_candidate=int(half),
                best_over_all=min(outcomes[0]),best_to_final_N=min(outcomes[1]),
                best_to_gap=min(outcomes[2]),minimizers=outcomes[0][min(outcomes[0])],
                new_overflow_positions=selected,
                histogram=','.join(f'{k}x{v}' for k,v in sorted(outcomes[0].items())))
        r[sums]+=1
    return None

if __name__=="__main__":
    rows=[row for name in ("cap_12","cap_all_12_s0","cap_all_12_s11","cap_all_12_s29",
                            "reserve_12_s0","reserve_12_s11","reserve_12_s29")
          if (row:=first_overflow(name)) is not None]
    table("ceiling.tsv",rows)
    for row in rows: print(row)
