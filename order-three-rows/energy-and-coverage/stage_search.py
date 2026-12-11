"""Greedy one-plane integer stages with full old sets, corrections and heights."""
import json
from pathlib import Path
import numpy as np
from scipy import fft

HERE = Path(__file__).resolve().parent


def parabola(p):
    nonsquares=set(range(1,p)) - {i*i%p for i in range(p)}
    w=min(nonsquares-{p-1,p-3,(-pow(3,-1,p))%p})
    return [(x,a*x*x%p) for a in (1,w,2*w*pow(1+w,-1,p)%p) for x in range(p)]


def apply(rows, mat, p):
    v=(rows @ mat.T) % p
    f=np.zeros((p,p),dtype=int)
    f[tuple(v.T)] = 1
    return f


def main():
    history=set()
    records=[]
    for p in (11,23,47,97,197,397):
        m=p*p
        rng=np.random.default_rng(9900+p)
        d=np.zeros((p,p),dtype=int)
        labels=np.fromiter(history,dtype=int)%m
        d[labels%p,labels//p]=1
        freq=fft.rfftn(d)
        rows=np.array(parabola(p))
        best=None
        caps=[]
        for j in range(48):
            mat=np.eye(2,dtype=int)
            if j:
                while True:
                    mat=rng.integers(p,size=(2,2))
                    if (mat[0,0]*mat[1,1]-mat[1,0]*mat[0,1])%p:
                        break
            f=apply(rows,mat,p)
            conv=np.rint(fft.irfftn(freq*fft.rfftn(f),s=f.shape)).astype(int)
            cap=int(conv.max())
            score=(cap,int((conv**2).sum()))
            caps.append(cap)
            if best is None or score < best[0]:
                best=(score,mat.copy(),np.argwhere(f))
        _,mat,uv=best
        # Double-check the maximum using integer accumulation of translated old indicators.
        ref=sum(np.roll(d,tuple(v),axis=(0,1)) for v in uv)
        assert int(ref.max())==min(caps)
        row=apply(rows,mat,p)
        selfsum=np.rint(fft.irfftn(fft.rfftn(row)**2,s=row.shape)).astype(int)
        assert selfsum.min()>=1 and selfsum.max()<=18
        raw=uv[:,0]+p*uv[:,1]
        residues=np.unique(np.r_[raw,(raw-p)%m])
        record=dict(p=p,past=len(history),residues=int(d.sum()),identity=caps[0],
                    median=float(np.median(caps)),best=min(caps),selfcap=int(selfsum.max()),
                    matrix=mat.tolist(),all_caps=caps)
        records.append(record)
        history.update(int(x+(j+1)*m) for x in residues for j in range(17))
        print(p,record['past'],record['residues'],caps[0],record['median'],min(caps),flush=True)
    (HERE/'stage_results.json').write_text(json.dumps(records,indent=1)+'\n')


if __name__=='__main__':
    main()
