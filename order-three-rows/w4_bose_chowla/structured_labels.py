"""Deterministic native labels and the two bounded digit directions."""
import csv
import sys
from itertools import combinations_with_replacement
from bc_scan import base, counts, digits, np


def main():
    writer=csv.writer(sys.stdout,lineterminator="\n")
    writer.writerow(['p','family','k','m','miss','fraction','R2','R3','digit_sum_plane','diagonal_line'])
    for p in [41,79,127]:
        n=p**3-1
        b=base(p)
        x,y,z=digits(b,p).T
        plane=int(np.bincount((x+y+z)%p).max())
        line=int(np.unique((y-x)%p+p*((z-x)%p),return_counts=True)[1].max())
        assert plane<=9 and line<=3
        for k in [3,6]:
            families={'progression':range(k),'radix4':[4**i for i in range(k)],
                      'negative_base':(-b[:k])%n}
            for name,ts in families.items():
                ts=list(map(int,ts))
                row=np.unique((b[:,None]+ts)%n)
                m=len({sum(t)%n for t in combinations_with_replacement(ts,3)})
                trip,r2=counts(row,p,n,False)
                if name=='negative_base':
                    assert r2>=k*(k-1)+1
                misses=int((trip==0).sum())
                writer.writerow([p,name,k,m,misses,misses/n,r2,trip.max(),plane,line])


if __name__=='__main__':
    main()
