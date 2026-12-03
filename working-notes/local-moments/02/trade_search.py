"""SAT discovery of two four-atom laws with identical degree-two moments."""
import argparse
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import json

class Formula:
    def __init__(self):
        self.last = 0
        self.rows = []
    def var(self):
        self.last += 1
        return self.last
    def clause(self,*lits):
        self.rows.append(' '.join(map(str,lits))+' 0\n')
    def counter(self,reps,gate,diag):
        # Force flags for at least one/two of the previous pairs.
        one,two=None,None
        for a in reps:
            if two: self.clause(gate,-two,-a)
            if one and diag: self.clause(gate,-diag,-one,-a)
            u,v=self.var(),self.var()
            self.clause(-a,u)
            if one:
                self.clause(-one,u)
                self.clause(-one,-a,v)
            if two: self.clause(-two,v)
            one,two=u,v

def search(N,prefix,seconds,seed,K=4,M=1):
    f=Formula()
    atoms=list(range(8))
    const=f.var()
    f.clause(const)
    x=[[const] for _ in atoms]
    types=[]
    for i in range(1,N+1):
        code=[f.var() for _ in range(3)]
        types.append(code)
        for s in atoms:
            v=f.var(); x[s].append(v)
            for k in range(8):
                value=([0,1]+[(s>>h&1)^a for h in range(3) for a in (0,1)])[k]
                f.clause(*[-b if k>>j&1 else b for j,b in enumerate(code)],v if value else -v)
            if i<=len(prefix): f.clause(v if prefix[i-1]=='1' else -v)
    for n in range(1,N+1):
        selector=f.var()
        for s in atoms:
            gate=selector if s.bit_count()%2 else -selector
            pairs=[x[s][n]]
            for i in range(1,(n+1)//2):
                v=f.var(); a,b=x[s][i],x[s][n-i]
                f.clause(-v,a); f.clause(-v,b); f.clause(v,-a,-b)
                pairs.append(v)
            diag=x[s][n//2] if n%2==0 else None
            if n>=M: f.clause(gate,*pairs,*([diag] if diag else []))
            if K==4:
                f.counter(pairs,gate,diag)
            else:
                for i,a in enumerate(pairs):
                    for b in pairs[:i]: f.clause(gate,-a,-b)
                    if K==2 and diag: f.clause(gate,-a,-diag)
    with TemporaryDirectory(dir='.') as wd:
        path=Path(wd)/'input.cnf'
        path.write_text(f'p cnf {f.last} {len(f.rows)}\n'+''.join(f.rows))
        result=subprocess.run(['kissat','-q',f'--time={seconds}',f'--seed={seed}',str(path)],stdout=subprocess.PIPE,text=True)
    if result.returncode==10:
        truth={int(t) for row in result.stdout.splitlines() if row.startswith('v ') for t in row.split()[1:]}
        sets=[[i for i,v in enumerate(row) if v in truth] for row in x]
        Path(f'trade_{N}.json' if (K,M)==(4,1) else f'trade_{N}_K{K}_M{M}.json').write_text(json.dumps(sets)+'\n')
    print(N,prefix,seed,result.returncode,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('N',type=int); p.add_argument('prefix'); p.add_argument('seconds',type=int); p.add_argument('seed',type=int)
    p.add_argument('--K',type=int,choices=(2,3,4),default=4); p.add_argument('--M',type=int,default=1)
    a=p.parse_args(); search(a.N,a.prefix,a.seconds,a.seed,a.K,a.M)
