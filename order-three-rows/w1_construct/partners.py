"""Select a diagonal scaling of the 3-cycle from overlap of old holes only."""
from bench import PRIMES, curve_k, metrics, np, write_csv

def overlap_grid(holes, p):
    x,y,z=np.where(holes)
    # Image of an old hole (x,y,z) is (s*y,t*z,x).
    sy=np.arange(1,p)[:,None]*y%p
    tz=np.arange(1,p)[:,None]*z%p
    return np.array([holes[u,tz,x].sum(axis=1) for u in sy])


def main():
    data={}
    for p in PRIMES:
        k=curve_k(p)
        _,cnt=metrics('K',p,k)
        holes=(cnt==0).reshape((p,)*3)
        data[p]=k,holes,overlap_grid(holes,p)
    score=sum(data[p][2][:12,:12] for p in (31,37,41))
    fixed=tuple(int(x)+1 for x in np.unravel_index(score.argmin(),score.shape))
    rows=[]
    for p,(k,holes,grid) in data.items():
        best=tuple(int(x)+1 for x in np.unravel_index(grid.argmin(),grid.shape))
        for name,(s,t) in [('cycle_selected',best),('cycle_frozen',fixed)]:
            l=[c[:,[1,2,0]]*[s,t,1]%p for c in k]
            row,_=metrics(name,p,k+l)
            row.update(s=s,t=t,old_pair=int(grid[s-1,t-1]),
                       random_ind=f'{int(holes.sum())**2/p**3:.8f}',
                       grid_mean=f'{grid.mean():.8f}',grid_max=int(grid.max()))
            rows.append(row)
        print(p,flush=True)
    write_csv('partners.csv',rows)

if __name__=='__main__':
    main()
