"""Check a concrete pair of truncated mixed-radix digit sets along both power sequences."""
from bisect import bisect_left
from fractions import Fraction as Q
from math import log


def aligned(u,v,p,q):
    vs=[v**b for b in range(1801)]
    phases=[]
    for left,right in [(4,16),(30,80),(120,200),(400,600),(800,1200)]:
        best=None
        for a in range(left,right+1):
            U=u**a
            # Compare exact integers q U and p V, including the two closest exponents.
            i=bisect_left(vs,(q*U+p-1)//p)
            for b in (i-1,i):
                V=vs[b]
                error=Q(abs(q*U-p*V),min(q*U,p*V))
                if best is None or error<best[0]:best=(error,a,b,U,V)
        phases.append(best[1:])
    return phases


def count(x,widths,owner):
    """All digits on layers of alternating parity belong to the selected side."""
    limit=x-1
    bases=[b//a for a,b in zip(widths,widths[1:])]
    choices=[1]
    for i,b in enumerate(bases):
        choices.append(choices[-1]*(b if i%2==owner else 1))
    total=0
    for i in reversed(range(len(bases))):
        digit,limit=divmod(limit,widths[i])
        full=i%2==owner
        total+=choices[i]*(digit if full else int(digit>0))
        if digit and not full:return total
    return total+1


def test(u,v,p,q):
    phases=aligned(u,v,p,q)
    widths=[1]
    for a,b,U,V in phases:
        old=widths[-1]
        # Smallest multiple of old >= both normalized heights.
        T=old*max((U+p*old-1)//(p*old),(V+q*old-1)//(q*old))
        assert U//u<T and V//v<T and U<=p*T and V<=q*T
        widths.append(T)
    end=max(phases[-1][2:])**2
    widths.append((end//widths[-1]+2)*widths[-1])
    # Direct list check before using the digit counter at the large cutoffs.
    for side in (0,1):
        seen=0
        for n in range(1501):
            if all((n//s)%(t//s)==0 for i,(s,t) in enumerate(zip(widths,widths[1:])) if i%2!=side):
                seen+=1
            assert count(n+1,widths,side)==seen
    largest=0;checks=0
    for j,(base,mant) in enumerate(((u,p),(v,q))):
        starts=[t[j] for t in phases]
        x=1;e=0
        while x<end:
            k=sum(s<=e for s in starts)
            A=count(x,widths,0);B=count(x,widths,1)
            extra=A*B-x
            assert 0<=extra
            T=widths[k]
            assert x<=widths[k+1]
            assert extra<=T*((x+T-1)//T)-x
            if k:
                x0=base**starts[k-1]
                assert x0*extra<=x*(mant*T-x0)
            largest=max(largest,float(Q(extra,x))*log(x))
            x*=base;e+=1;checks+=1
    print(f'{u},{v} first multiples {p},{q}: {checks} integer cutoffs, max (E/x) log x = {largest:.6f}')
    print('selected exponents:',[(h[0],h[1]) for h in phases])


if __name__=='__main__':
    for args in ((2,3,1,1),(2,3,1,2),(3,5,2,3),(6,10,5,7)):
        test(*args)
