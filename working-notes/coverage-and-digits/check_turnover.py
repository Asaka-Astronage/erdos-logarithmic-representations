"""Minimum number of exceptions to a copied previous shell, fixed origin or cyclic shift."""
import json,subprocess
from pathlib import Path
out=Path("shell_turnover_checks.jsonl")
completed={(r["M"],r["denominator"],r["free_shift"]) for line in out.read_text().splitlines() if (r:=json.loads(line))} if out.exists() else set()
worker=subprocess.Popen(["./shell_turnover"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
try:
 for M in range(4,58):
    for p in (2,3):
      if 2*M-1>(114 if p==2 else 72):continue
      for rot in (False,True):
        if (M,p,rot) in completed:continue
        def ask(t):
            worker.stdin.write(f"{M} {p} {t} {int(rot)}\n");worker.stdin.flush()
            return list(map(int,worker.stdout.readline().split()))
        nodes=[]
        for t in range(M+1):
            passed,count,*A=ask(t);nodes.append(count)
            if passed:break
        assert passed and A[:2]==[0,1]
        degrees=[0]*(4*M)
        for i,a in enumerate(A):
            for b in A[i:]:degrees[a+b]+=1
        assert max(degrees)<=2 and all(sum(v==0 for v in degrees[:i+1])**p<=i for i in range(2*M))
        old={a for a in A if a<M}; current={a-M for a in A if a>=M}
        score,shift=min((len(current-{(b+s)%M for b in old}),s) for s in (range(M) if rot else [0]))
        assert score==t
        line=dict(M=M,denominator=p,free_shift=rot,minimum=t,shift=shift,points=A,exhausted_smaller=nodes[:-1],positive_nodes=nodes[-1])
        with out.open('a') as f:print(json.dumps(line,separators=(',',':')),file=f)
finally:
    worker.terminate()
