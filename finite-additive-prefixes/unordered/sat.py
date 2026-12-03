import subprocess, itertools, sys, json, os, tempfile
def solve(N,K,S=None,forbid=[]):
    v=[0]; cl=[]
    def nv(): v[0]+=1; return v[0]
    x=[nv() for _ in range(N+1)]
    cl += [[x[0]],[x[1]]]
    for n in range(N+1):
        pairs=[(a,n-a) for a in range(0,n//2+1)]
        ps=[]
        for a,b in pairs:
            p=nv(); ps.append(p)
            cl.append([-p,x[a]]); cl.append([-p,x[b]]); cl.append([-x[a],-x[b],p])
        cl.append(ps)  # covered
        for c in itertools.combinations(ps,K+1): cl.append([-q for q in c])
    if S is not None:  # at most S of x via sequential counter
        s=[[nv() for j in range(S)] for i in range(N+1)]
        for i in range(N+1):
            cl.append([-x[i],s[i][0]])
            if i>0:
                for j in range(S):
                    cl.append([-s[i-1][j],s[i][j]])
                    if j>0: cl.append([-x[i],-s[i-1][j-1],s[i][j]])
                cl.append([-x[i],-s[i-1][S-1]])
    for A in forbid: cl.append([-x[i] if i in A else x[i] for i in range(N+1)])
    f=tempfile.NamedTemporaryFile('w',suffix='.cnf',delete=False,dir='.')
    f.write(f"p cnf {v[0]} {len(cl)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in cl)); f.close()
    out=subprocess.run(['kissat','-q',f.name,'--time=120'],capture_output=True,text=True).stdout
    os.unlink(f.name)
    if 's SATISFIABLE' not in out: return None if 'UNSAT' in out else 'TIMEOUT'
    val=set(int(t) for l in out.splitlines() if l.startswith('v') for t in l.split()[1:] if int(t)>0)
    return [i for i in range(N+1) if x[i] in val]
def r_un(A,N):
    S=set(A); return [sum(1 for a in A if a<=n-a and n-a in S) for n in range(N+1)]
if __name__ == "__main__":
    res={}
    for N in range(20,81,4):
        decision = solve(N,2)
        if decision == 'TIMEOUT':
            raise RuntimeError(f'No decision on cap 2 for N={N}')
        if decision is None:
            K=3
        else: K=2
        lo=2; best=None
        for S in range(4,N):
            A=solve(N,K,S)
            if A == 'TIMEOUT':
                raise RuntimeError(f'No decision on cardinality {S} for N={N}')
            if isinstance(A,list): best=A; break
        rr=r_un(best,N); assert min(rr)>=1 and max(rr)<=K
        print(N,"K",K,"|A|",len(best),best,"gaps",[b-a for a,b in zip(best,best[1:])],flush=True)
        res[N]={"K":K,"A":best}
    json.dump(res,open('opt.json','w'))
