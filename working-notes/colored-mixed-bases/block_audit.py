"""Exhaustively test the start-set implication with and without disjointness."""
import json
from pathlib import Path


def sums(side):
    result={}
    for i,x in enumerate(side):
        for y in side[i:]:
            n=x+y
            result[n]=result.get(n,0)+1
    return max(result.values())


def scan():
    rows=[]
    for g in range(1,7):
        disjoint=obey=overlap_bad=0
        example=None
        for step in range(1,7):
            for mask in range(1<<12):
                starts=[0]+[i+1 for i in range(12) if mask>>i&1]
                points={s+i*step for s in starts for i in range(g)}
                disjointness=len(points)==len(starts)*g
                if disjointness:
                    disjoint+=1
                sidon=sums(starts)==1
                cap=sums(sorted(points))
                if disjointness and cap<=g:
                    obey+=1
                    assert sidon
                if not disjointness and cap<=g and not sidon:
                    overlap_bad+=1
                    if example is None:
                        example=dict(step=step,starts=starts,A=sorted(points),cap=cap)
        rows.append(dict(g=g,trials=6*(1<<12),disjoint=disjoint,disjoint_with_cap=obey,
                         failures_without_disjointness=overlap_bad,counterexample=example))
    Path('evidence/block_audit.json').write_text(json.dumps(rows,indent=2)+'\n')
    print([(r['g'],r['disjoint_with_cap'],r['failures_without_disjointness']) for r in rows])


if __name__=='__main__':
    scan()
