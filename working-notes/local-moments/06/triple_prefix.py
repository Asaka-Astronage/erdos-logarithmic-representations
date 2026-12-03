"""Discover cubic certificates by propagating impossible signed events."""
from itertools import combinations, product
from pathlib import Path
import json
import sys

def discover(k, m, end):
    scopes = []
    for n in range(1,end+1):
        cube = (1 << (1 << n))-1
        bits = {}
        for i in range(1,n+1):
            run = 1 << (i-1)
            stripe = ((1 << run)-1) << run
            bits[i] = stripe * (cube // ((1 << (2*run))-1))
            bits[-i] = cube ^ bits[i]
        allowed = bytearray(((1<<n)+7)//8)
        for atom in range(1<<n):
            count = 2 * ((atom>>(n-1))&1)
            for i in range(1,(n+1)//2):
                count += 2 * (atom>>(i-1) & atom>>(n-i-1) & 1)
            if n%2==0:
                count += (atom>>(n//2-1))&1
            if int(n>=m)<=count<=k:
                allowed[atom//8] |= 1<<(atom%8)
        scopes.append((bits,int.from_bytes(allowed,'little')))
    order=[]
    forbidden=set()
    while True:
        before=len(order)
        for n,(bits,live) in enumerate(scopes,1):
            def mask(event):
                v = bits[event[0]]
                for lit in event[1:]: v &= bits[lit]
                return v
            for _,event in order:
                if max(map(abs,event))<=n:
                    live &= ~mask(event)
            if not live:
                order.append((n,()))
                return order
            for d in range(1,4):
                for indices in combinations(range(1,n+1),d):
                    for event in product(*[(i,-i) for i in indices]):
                        if any(sub in forbidden for size in range(1,d+1)
                               for sub in combinations(event,size)):
                            continue
                        if not live & mask(event):
                            forbidden.add(event)
                            order.append((n,event))
        if before==len(order):
            print('fixed point', len(order))
            return None

if __name__=='__main__':
    k,m,n=map(int,sys.argv[1:])
    proof=discover(k,m,n)
    if proof:
        Path(f'cubic_{k}_{m}_{n}.json').write_text(json.dumps(proof,separators=(',',':'))+'\n')
        print('contradiction',k,m,n,len(proof))
