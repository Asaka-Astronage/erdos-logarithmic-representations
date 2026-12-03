"""Constructive lower bounds in the two unranked rows. A bounded-width
search discards states and therefore makes no nonexistence claims."""
import argparse
import heapq
import json
from pathlib import Path
import random
from sat import validate


def merge(counts, new):
    if counts[-1]&new:
        return None
    return (counts[0]|new,)+tuple(v|(w&new) for v,w in zip(counts[1:],counts))


def child(st,t,mask):
    a,b,c,u,v=st
    bit=1<<t
    if mask&1:
        u=merge(u,(a|bit)<<t)
        c=merge(c,b<<t)
        if u is None or c is None:
            return None
        a|=bit
    if mask&2:
        v=merge(v,(b|bit)<<t)
        c=merge(c,a<<t)
        if v is None or c is None:
            return None
        b|=bit
    if not c[0]&bit:
        return None
    return a,b,c,u,v


def unpack(mask):
    return [i for i in range(mask.bit_length()) if mask>>i&1]


def seed_states(k,g,baseline):
    # These were the completed ranked runs used by the archived search.
    distances=range(7) if (k,g)==(2,3) else range(1,4)
    files=[Path(f'evidence/pairrank_{k}_{g}_{d}.json') for d in distances]
    root=json.loads(Path('evidence/main_2_2.json').read_text())['examples']
    pairs=list(root)
    if baseline:
        pairs.append([baseline['A'],baseline['B']])
    for f in files:
        z=json.loads(f.read_text())
        pairs.append([z['A'],z['B']])
    states={}
    for a,b in pairs:
        st=0,0,(0,)*k,(0,)*g,(0,)*g
        for t in range(max(a+b)+1):
            mask=(t in a)+2*(t in b)
            st=child(st,t,mask)
            if st is None:
                break
            if mask and t>=4:
                states[t,st[0],st[1]]=st
    return [(key[0],v) for key,v in states.items()]


def optimize(k,g,width,rounds,baseline=None):
    rng=random.Random(210004+k+10*g+1000*bool(baseline))
    best=baseline['N']-2 if baseline else -1
    witness=[baseline['A'],baseline['B']] if baseline else None
    total=0
    roots=seed_states(k,g,baseline)
    for run in range(rounds):
        t,st=rng.choice(roots)
        beam=[st]
        noise=rng.choice((6,12,22))
        while beam and t<550:
            choices=[]
            for row in beam:
                total+=1
                mask=row[2][0]
                hole=(mask^(mask+1)).bit_length()-1
                if hole-1>best:
                    best=hole-1
                    witness=[unpack(row[0]),unpack(row[1])]
                    validate(*witness,k,g,-1,best,0,'global',False)
                for mode in range(4):
                    nxt=child(row,t+1,mode)
                    if nxt is None:
                        continue
                    covered=nxt[2][0]
                    future=((covered>>(t+1))&((1<<55)-1)).bit_count()
                    gap=(covered^(covered+1)).bit_length()-1
                    saturated=sum(((counts[-1]>>(t+1))&((1<<80)-1)).bit_count()
                                  for counts in (nxt[2],nxt[3],nxt[4]))
                    score=3*(gap-t)+2*future-saturated//3+rng.randrange(noise)
                    choices.append((score,rng.getrandbits(56),nxt))
            t+=1
            beam=[e[2] for e in heapq.nlargest(width,choices)]
        if run%4==3 and witness:
            # Subsequent runs may revisit an early prefix of the best new pair.
            a,b=witness
            st=0,0,(0,)*k,(0,)*g,(0,)*g
            for t in range(max(a+b)+1):
                mode=(t in a)+2*(t in b)
                st=child(st,t,mode)
                if mode and t>=8 and rng.randrange(4)==0:
                    roots.append((t,st))
    return dict(K=k,g=g,N=best+2,width=width,rounds=rounds,visited=total,A=witness[0],B=witness[1])


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--width',type=int,default=96)
    ap.add_argument('--rounds',type=int,default=350)
    ap.add_argument('--refine',action='store_true')
    ap.add_argument('--case',choices=('2,3','3,2'))
    args=ap.parse_args()
    cases=[tuple(map(int,args.case.split(',')))] if args.case else [(2,3),(3,2)]
    for k,g in cases:
        source=Path(f'evidence/lower_free_{k}_{g}.json')
        baseline=json.loads(source.read_text()) if args.refine else None
        row=optimize(k,g,args.width,args.rounds,baseline)
        target=Path(f'evidence/lower_refined_{k}_{g}.json') if args.refine else source
        target.write_text(json.dumps(row)+'\n')
        print(row,flush=True)
