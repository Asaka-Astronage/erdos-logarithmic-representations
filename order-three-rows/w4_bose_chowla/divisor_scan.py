"""Every odd prime in [128,65536), all divisors of its cyclotomic value."""
import csv
import sys
from math import gcd,isqrt,log
from bisect import bisect_left
from collections import defaultdict

limit=65536
sieve=bytearray([1])*(limit+2)
sieve[0:2]=bytes(2)
for i in range(2,isqrt(limit+1)+1):
    if sieve[i]:
        sieve[i*i::i]=bytes(len(sieve[i*i::i]))
primes=[i for i,v in enumerate(sieve) if v]
rows=defaultdict(list)
for p in primes:
    if not 128<=p<limit:
        continue
    n=p*p+p+1
    divs=[1]
    factors=[]
    for r in primes:
        if r*r>n:
            break
        if n%r==0:
            factors.append(r)
            old=divs[:]
            power=1
            while n%r==0:
                power*=r
                n//=r
                divs.extend(d*power for d in old)
    if n>1:
        factors.append(n)
        divs += [d*n for d in divs]
    assert max(divs)==p*p+p+1
    for name,lo,hi,ds in [('all',4*p,6*p,divs),('prime',4*p,6*p,factors),
            ('slow',p*log(p)**(1/3),2*p*log(p)**(1/3),divs)]:
        ds=sorted(q for q in ds if gcd(q,p-1)==1)
        i=bisect_left(ds,lo)
        if i<len(ds) and ds[i]<=hi:
            rows[(p.bit_length()-1,name)].append(p)
writer=csv.writer(sys.stdout,lineterminator="\n")
writer.writerow(['lower','upper_exclusive','primes','window','hits','first','last','max_consecutive_ratio_interblock'])
for name in ['all','prime','slow']:
    prev=None
    for j in range(7,16):
        hits=rows[(j,name)]
        joined=([prev] if prev is not None else [])+hits
        writer.writerow([2**j,2**(j+1),bisect_left(primes,2**(j+1))-bisect_left(primes,2**j),
                         name,len(hits),hits[0] if hits else '',hits[-1] if hits else '',
                         max((b/a for a,b in zip(joined,joined[1:])),default='')])
        if hits:
            prev=hits[-1]
