"""Donor tests on actual integer prefixes and exact horizontal checks in the seven-band construction."""
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt

from packing import previous_generator
from check import pair_counts


def transfer_rows():
    generate=previous_generator()
    for n in (64,128,256):
        tot=Counter()
        for seed in range(45):
            p,counts=generate(n,seed)
            high_by_s={}
            for s in range(n,2*n):
                if counts[s] == 4:
                    big=tuple(sorted(y for y in p if 2*y>s and s-y in p))
                    assert len(big)==4
                    high_by_s[s]=big
            diffs=Counter(b-a for a,b in combinations(sorted(p),2))
            records=Counter()
            bounds=(3,4,6,10)
            for t,w in high_by_s.items():
                for y,z in combinations(w,2):
                    moves=sorted(u-y for u in p if u>y and z+u-y in p)
                    for d,dp in combinations(moves,2):
                        for bound in bounds:
                            if diffs[z-y]<=bound:
                                records[bound,dp-d]+=1
            for (bound,e),count in records.items():
                upper=diffs[e]*(diffs[e]-1)*(bound-2)*(bound-3)//4
                assert count<=upper
            tot["same-pair-records-B10"]+=sum(cnt for (b,e),cnt in records.items() if b==10)
            # Receivers and donors can be transferred if every old low is below every cut.
            for left in range(n,2*n,max(2,n//8)):
                right=min(2*n,left+max(2,n//8))
                groups=defaultdict(list)
                for t,w in high_by_s.items():
                    if not left<=t<right or not (min(w)>(right-1)/2 and max(w)<=left):
                        continue
                    if max(t-y for y in w)>=left//2+1:
                        continue
                    shifts=Counter(y-x for x in w for y in p if y>x)
                    active=sorted(d for d,m in shifts.items() if m>=2)
                    d=active[0] if active else 0
                    shape=tuple((e-d,shifts[e]) for e in active)
                    groups[shape].append((t,w,d))
                for shape,donors in groups.items():
                    tot["donors"]+=len(donors)
                    tot["terminal"]+=len(donors)*(not shape)
                    tot["one"]+=len(donors)*(len(shape)==1)
                    tot["many"]+=len(donors)*(len(shape)>1)
                    fset={t+d for t,w,d in donors}
                    # Test the local implication for every receiver in this band,
                    # including receivers outside the donor family.
                    for s in range(left,right):
                        cut=s//2+1
                        yset={y for y in p if cut<=y<4*cut}
                        base=pair_counts(yset)
                        for t,w,d in donors:
                            if shape and s+d not in fset:
                                continue
                            xs={s-y for y in w}
                            assert min(xs)>=0 and max(xs)<cut
                            combined=pair_counts(yset|xs)
                            assert combined[s]==4
                            assert all(m<=4 for f,m in combined.items()
                                       if 2*cut<=f<4*cut and base[f]<=3)
                            tot["checked"]+=1
                            tot["nonself"]+=(s!=t)
                            tot["shaped-nonself"]+=bool(shape) and s!=t
        print("cuts",n,dict(tot))


def paper_box(p):
    assert all(p%d for d in range(2,isqrt(p)+1))
    def box(a,b):
        return range((a*p+999)//1000,b*p//1000+1)
    count=0
    retained=Counter()
    few=(1,2,3,5,7,11,13,17,19,23,29)
    for i in box(659,661):
        for j in box(299,301):
            if (5*i-3*j-2*p)%8:
                continue
            for k in box(539,541):
                if (4*k-j+p)%5:
                    continue
                js=(i-j)//2
                si=i+j-js
                jf=(4*k-j+p)//5
                kf=j+k-jf
                di=3*i-4*k+p
                kd=k-i+di
                assert 0 < 3*i-si-p < 4*p//10 and (3*i-si-p)%4==0
                assert 10*p<=100*js<=44*p and 51*p<=100*jf<=62*p
                assert 63*p<=100*si<=94*p and 63*p<=100*di<=94*p
                assert 20*p<=100*kf<=32*p and 64*p<=100*kd<=77*p
                count+=1
                for scale in few:
                    def g(a,i): return 4*p*i+(scale*a*i*i+p//2)%p
                    ok=(g(3,j)+g(1,i)==g(3,js)+g(1,si)
                        and g(3,j)+g(2,k)==g(3,jf)+g(2,kf)
                        and g(2,k)-g(1,i)==g(2,kd)-g(1,di))
                    retained[scale]+=ok
    best=max(few,key=lambda z:retained[z])
    print("paper box",p,"index triples",count,"simultaneous integer seeds",retained[best],
          "lambda",best)


if __name__=="__main__":
    for p in (5003,10009,20011):
        paper_box(p)
    transfer_rows()
