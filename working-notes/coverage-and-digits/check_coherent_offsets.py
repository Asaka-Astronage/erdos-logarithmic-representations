"""Backtrack point-dependent multiples of one coherent residue and audit the unique finite witness."""
from collections import Counter
import json
from pathlib import Path


for J in (9, 13, 16):
    depth=5
    for r in (1, 3):
        omega = 0xCAA79D
        B=2
        largest=0
        for a in range(2**J):
            z=a
            coeff=0
            for k in range(J-1,J-depth-1,-1):
                q=2**(k-r)
                if z >= 2**k:
                    value = (z*z+3*z+1)%5-2
                    shift = value*(omega%q)+(z%7-3)*q
                    z=(z-shift)%2**k
                    coeff+=value
                assert (a-z-coeff*omega)%q==0
                assert abs(coeff)<=(J-k)*B
                largest=max(largest,abs(coeff))
        print(json.dumps(dict(J=J,r=r,omega=omega%(2**J),points=2**J,
                   depth=depth,max_coefficient=largest)))

witness=next(json.loads(s) for s in Path('shell_turnover_checks.jsonl').read_text().splitlines()
             if json.loads(s)['M']==57 and json.loads(s)['denominator']==2)
points=witness['points']
for R in (113,114):
    totals=[0]*5
    joint=Counter()
    stagewise=[]
    for m in (2,4,8,16,32,64):
        left={x for x in points if x<m}
        right={x-m for x in points if m<=x<=min(R,2*m-1)}
        costs=[len(right-{(x+s)%m for x in left}) for s in range(m)]
        partial=[costs[0],min(costs[s%m] for s in range(-1,2)),
                 min(costs[s%m] for s in range(-2,3)),min(costs)]
        for i, cost in enumerate(partial):
            totals[i]+=cost
        for s in range(64):
            joint[s]+=costs[s%m]
        stagewise.append(partial)
    totals[-1]=min(joint.values())
    audit=next(json.loads(s) for s in Path('multishell_checks.jsonl').read_text().splitlines()
               if json.loads(s)['R']==R)
    assert audit['valid']==1
    assert totals==[audit[k] for k in ('no_shift','width1','width2','independent','coherent')]
    print(json.dumps(dict(R=R,costs=totals,independent_by_stage=[row[3] for row in stagewise],
                    coherent_minimizers=[s for s in joint if joint[s]==min(joint.values())])))
