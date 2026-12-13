"""Build the actual modular identity submatrices in ET.md. NumPy, python3.
The p=127 check takes an optional path to Wave 7 repair.jsonl on the Mac.
"""
import numpy as np
from pathlib import Path
import sys,json,argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
from mixed import table

def independent(M,prime):
    k=len(M);f=M%prime!=0
    assert np.all(np.diag(M)%prime==1)
    edges=f|f.T
    np.fill_diagonal(edges,False)
    alive=np.ones(k,dtype=bool); chosen=[]
    degrees=edges.sum(axis=1)
    while alive.any():
        v=np.where(alive,degrees,k+1).argmin()
        chosen.append(int(v))
        out=alive & edges[v]; out[v]=True
        alive[out]=False
        degrees-=edges[out,:].sum(axis=0)
    J=sorted(chosen)
    assert np.array_equal(M[np.ix_(J,J)]%prime,np.eye(len(J),dtype=int))
    return J,int(edges.sum()//2)

def rank_mod(A,q):
    m=A.copy()%q
    r=0
    for j in range(m.shape[1]):
        ids=np.flatnonzero(m[r:,j])
        if not ids.size: continue
        i=ids[0]+r
        m[[r,i]]=m[[i,r]]
        m[r,j:]=m[r,j:]*pow(int(m[r,j]),-1,q)%q
        h=np.flatnonzero(m[r+1:,j])+r+1
        if len(h): m[h,j:]=(m[h,j:]-m[h,j,None]*m[r,j:])%q
        r+=1
    return r

def integer_case(R):
    p=R['p']
    a,b=R['offset']
    x,y=np.nonzero(table(p,np.array(R['M']),a,b))
    A=np.sort(x+p*y+p*p)
    S=A[:,None]+A
    count=np.bincount(S.ravel())
    H=count[S]
    assert np.array_equal(H%2,np.isin(S,2*A))
    I,e=independent(H,2)
    k=len(A);cap=int(count.max())
    assert cap<=36 and 2*e<=k*(cap-1) and len(I)*cap>=k
    r=rank_mod(H,2);assert r>=len(I)
    print('Integer, raw chosen one-plane points p, k, ordered cap, graph edges, independent size, full rank mod 2:',p,k,cap,e,len(I),r,flush=True)
    return dict(p=p,raw_points=A.tolist(),independent=I)

def cube_case(rec):
    p=rec['p'];k=rec['k']
    A=np.array(rec['points'],dtype=np.int64)
    assert len(np.unique(A,axis=0))==k
    pack=lambda x: (x[...,0]*p+x[...,1])*p+x[...,2]
    pair=np.bincount(pack((A[:,None]+A)%p).ravel(),minlength=p**3).reshape((p,)*3)
    tri=sum(np.roll(pair,tuple(z),axis=(0,1,2)) for z in A)
    assert tri.sum()==k**3 and np.count_nonzero(tri==0)==rec['holes']==0
    assert tri.max()==rec['peak']==177 and pair.max()==rec['pair_peak']==8
    normals=[[1,i,j] for i in range(p) for j in range(p)]+[[0,1,i] for i in range(p)]+[[0,0,1]]
    planes=max(int(np.bincount(A@v%p).max()) for v in normals)
    assert planes==14
    idx=pack((2*A[:,None]+A)%p)
    H=tri.ravel()[idx]
    assert np.array_equal(H%3,np.isin(idx,pack(3*A%p)))
    I,e=independent(H,3)
    assert 3*e<=int(np.diag(H).sum())-k
    assert len(I)*(2*int(tri.max())+1)>=3*k
    r=rank_mod(H,3);assert r>=len(I)
    print('Finite field p, k, covered targets, pair/plane/triple caps:',p,k,p**3,pair.max(),planes,tri.max())
    print('Graph edges, independent size, full rank mod 3:',e,len(I),r)
    return dict(p=p,k=k,independent=I)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--repair',type=Path)
    ap.add_argument('--save',type=Path)
    opt=ap.parse_args()
    hist=Path(__file__).resolve().parent.parent/'logs'/'mixed.json'
    info={'ordered_integers':integer_case(json.loads(hist.read_text())['greedy'][-1])}
    if opt.repair:
        r=next(v for v in map(json.loads,opt.repair.read_text().splitlines()) if v['p']==127)
        info['ordered_triples']=cube_case(r)
    if opt.save:opt.save.write_text(json.dumps(info,separators=(',',':'))+'\n')
    print('PASS. Both matrix indices use the same row and column ordering.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('No -O')
    main()
