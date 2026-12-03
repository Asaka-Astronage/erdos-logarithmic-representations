"""Fit cyclic moments with arbitrary exceptional edges and a symmetry subgroup."""
from probe import P,U,V,atoms,coordinates,m,np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from itertools import combinations
import argparse, json

def solve(rows,H=(1,),name='fit',cap=450):
    H=list(H)
    def orbit(t):
        return {tuple(sorted(g*i%m for i in t)) for g in H}
    def rep(t):
        return min(orbit(t))
    requested={r for t in rows for r in orbit(t)}
    covered=set().union(*requested)
    requested.update((i,) for i in P if i not in covered)
    rows=sorted({rep(t) for t in requested})
    roots=sorted({rep(t) for t in coordinates})
    idx={t:j for j,t in enumerate(roots)}
    hmap=np.array([idx[rep(t)] for t in coordinates])
    dim=len(coordinates)
    # One common coordinate per orbit; a row's conditional masses may vary freely.
    X=[]; Y=[]; D=[]
    b=[]; col=len(roots)+1
    rng=np.random.default_rng(19)
    for row in rows:
        ids=np.flatnonzero((U[:,list(row)]==1).all(axis=1))
        if cap and len(ids)>cap:
            ids=np.sort(rng.choice(ids,cap,replace=False))
        vals=V[ids]
        r,c=np.where(vals.T)
        offset=len(b)
        X.extend(offset+r);Y.extend(col+c);D.extend([1]*len(c))
        X.extend([offset+dim]*len(ids));Y.extend(range(col,col+len(ids)));D.extend([1]*len(ids))
        # an interior feasible point helps exact rounding later
        X.extend(offset+np.arange(dim));Y.extend([len(roots)]*dim);D.extend(vals.mean(axis=0))
        X.extend(offset+np.arange(dim));Y.extend(hmap);D.extend([-1]*dim)
        X.append(offset+dim);Y.append(len(roots));D.append(1)
        b.extend([0]*dim+[1])
        col+=len(ids)
    A=coo_matrix((D,(X,Y)),shape=(len(b),col)).tocsc()
    print('start',name,len(rows),A.shape,A.nnz,flush=True)
    cost=np.zeros(col);cost[len(roots)]=-1
    fit=linprog(cost,A_eq=A,b_eq=b,method='highs-ipm',options={'time_limit':120,'run_crossover':'off'})
    print('done',name,fit.message,fit.fun,flush=True)
    if fit.success:
        json.dump({'rows':rows,'group':H,'coords':coordinates,'x':fit.x[hmap].tolist(),'min':-fit.fun},open(name+'.json','w'))
    return fit
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tag')
    p.add_argument('--step',type=int,default=1)
    p.add_argument('--seeds',default='1')
    p.add_argument('--missing',default='')
    p.add_argument('--good',action='store_true')
    p.add_argument('--cap',type=int,default=0)
    args=p.parse_args()
    group=sorted({pow(2,i*args.step,19) for i in range(18)})
    omitted={int(x) for x in args.missing.split(',') if x}
    seeds=[int(x) for x in args.seeds.split(',') if x]
    rows=[tuple(sorted((j,4*j%19))) for j in seeds if j not in omitted]
    if args.good:
        rows += [t for t in combinations(P,2) if t[0]*4%19!=t[1] and t[1]*4%19!=t[0]]
    solve(rows,group,args.tag,args.cap)
