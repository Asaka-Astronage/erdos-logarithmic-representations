"""Independent verification by integer polynomial multiplication from standalone JSON certificates."""
import json
from itertools import combinations,combinations_with_replacement,product
from math import isqrt
from pathlib import Path

root=Path(__file__).resolve().parent

def main(file):
    obj=json.loads(file.read_text());q=obj['p']**2;z=obj['reflect'];org=obj['centres']
    tables=obj['base_tables'];L=len(tables);assert L==obj['L'] and len(org)==L+1
    A={('R',i):row for i,row in enumerate(tables)}
    A.update({('U',i):sorted(z-v for v in row) for i,row in enumerate(tables)})
    width=max(len(a) for a in A.values()).bit_length()
    size=(width+7)//8;radix=1<<(size*8)
    def pack(row):
        y=min(row);raw=bytearray((max(row)-y+1)*size)
        for x in row:raw[(x-y)*size]=1
        return y,int.from_bytes(raw,'little')
    data={i:pack(a) for i,a in A.items()}
    def mult(i,j):
        mi,pi=data[i];mj,pj=data[j];n=1+max(A[i])+max(A[j])-mi-mj
        raw=(pi*pj).to_bytes(n*size,'little')
        h=[int.from_bytes(raw[k:k+size],'little') for k in range(0,len(raw),size)]
        return mi+mj,h
    peaks={};private=0
    for i,j in combinations_with_replacement(A,2):
        low,f=mult(i,j); assert sum(f)==len(A[i])*len(A[j])
        peaks[i,j]=peaks[j,i]=(1 if i==j else 2)*max(f)
        if i!=j:continue
        row=A[i];sp=set(row)
        assert all(low<=n<low+len(f) and f[n-low] for n in range(q,2*q))
        unique={n for n in range(q,2*q) if f[n-low] in (1,2)}
        assert all(any(n-a in sp for n in unique) for a in row)
        private+=len(row)
    for j,center in enumerate(org):
        assert obj['target_intervals'][j]==[2*center+q,2*center+2*q-1]
    menus=[[('R',0)]]+[[('R',i),('U',i-1)] for i in range(1,L)]+[[('U',L-1)]]
    bounds=[]
    for i,j in combinations_with_replacement(range(L+1),2):
        a=min(min(A[k]) for k in menus[i])+min(min(A[k]) for k in menus[j])+org[i]+org[j]
        b=max(max(A[k]) for k in menus[i])+max(max(A[k]) for k in menus[j])+org[i]+org[j]
        bounds.append((a,b,i,j))
    ordered=sorted(bounds);assert all(a[1]<b[0] for a,b in zip(ordered,ordered[1:]))
    for j,(u,v) in enumerate(obj['target_intervals']):
        assert all(b<u or v<a for a,b,h,k in bounds if (h,k)!=(j,j))
    proper=[]
    for miss in range(L+1):
        ks=[('R',j) if j<miss else ('U',j-1) for j in range(L+1) if j!=miss]
        proper.append(max(peaks[a,b] for a,b in combinations_with_replacement(ks,2)))
    assert proper==obj['peaks_after_omitting_one']
    best=min(max(peaks[a,b] for a,b in combinations_with_replacement(ks,2)) for ks in product(*menus))
    assert best==obj['best_peak_all_requirements'] and max(proper)<best
    # At the largest physical heights these finite windows can be much wider than the test interval.
    ws=[]
    for j,vs in enumerate(menus):
        w=0
        for k in vs:
            row=[x+org[j] for x in A[k]];right=0
            for i,x in enumerate(row):
                while right<len(row) and row[right]<=x+isqrt(x):right+=1
                w=max(w,right-i)
        ws.append(w)
    print(file.name,'certified private endpoints',private,'sum-pair regions',len(bounds),
          'all/one-omitted peaks',best,max(proper),'actual window maxima',ws)
if __name__=='__main__':
    for file in sorted(root.glob('concrete_checkpoints_*.json')):main(file)
