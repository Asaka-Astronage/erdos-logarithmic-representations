from bench import *


def main():
    rows, checks = [], []
    for p in PRIMES:
        k = curve_k(p)
        base, counts = metrics('K',p,k)
        rows.append(base)
        holes = (counts==0).reshape((p,)*3)
        col = sum_counts(k,p).reshape((p,)*3)
        for name, ix in [('swap_yz',(0,2,1)),('cycle',(1,2,0))]:
            lk = [c[:,ix] for c in k]
            row, _ = metrics(name,p,k+lk)
            rows.append(row)
            # Every cross type uses one or two colors from each copy.
            cross = [int(sum_counts([ (k+lk)[i] for i in tri],p).max())
                     for tri in combinations_with_replacement(range(6),3)
                     if tri[0]<3<=tri[2]]
            transformed = col.transpose(ix)
            grid=np.indices((p,)*3)
            fixed=np.all(grid==grid[list(ix)],axis=0)
            F=int(fixed.sum()); N=p**3; m=base['miss']
            random_mask=F*m/N+(N-F)*m*(m-1)/(N*(N-1))
            checks.append(dict(name=name,p=p,chi170=(pow(170,(p-1)//2,p)+1)%p-1,
                single_miss=base['miss'],paired_miss=int((holes & holes.transpose(ix)).sum()),
                independent=f"{base['miss']**2/p**3:.8f}",full_miss=row['miss'],
                fixed_targets=F,fixed_holes=int((fixed&holes).sum()),
                random_mask=f'{random_mask:.8f}',
                colored_miss=int((col==0).sum()),colored_pair=int(((col==0)&(transformed==0)).sum()),
                colored_ind=f'{(col==0).sum()**2/p**3:.5f}',cross_max=max(cross),
                cross_types=len(cross)))
        print(p,flush=True)
    write_csv('flags.csv',rows)
    write_csv('overlap.csv',checks)

if __name__=='__main__':
    main()
