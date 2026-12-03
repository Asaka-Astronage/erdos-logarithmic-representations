"""Test the alternative to complete short blocks, requiring isolated points in both colors."""
import argparse
import heapq
import json
from pathlib import Path
import random

from extend import child, seed_states, unpack
from sat import validate


def isolated(mask, radius):
    neighbors=0
    for distance in range(1,radius+1):
        neighbors |= (mask<<distance) | (mask>>distance)
    return mask & ~neighbors


def probe(k,g,radius,width,rounds):
    baseline=json.loads(Path(f'evidence/lower_refined_{k}_{g}.json').read_text())
    roots=seed_states(k,g,baseline)
    rng=random.Random(1047203+1000*k+10*g+radius)
    best=-1
    answer=None
    examined=0
    for run in range(rounds):
        t,state=rng.choice(roots)
        beam=[state]
        noise=rng.choice((6,12,22))
        while beam and t<510:
            children=[]
            for a,b,c,u,v in beam:
                examined+=1
                gap=(c[0]^(c[0]+1)).bit_length()-1
                T=gap-1
                if T>best:
                    lower=max(1,T//8)
                    ia=isolated(a,radius)>>lower
                    ib=isolated(b,radius)>>lower
                    if min(ia.bit_count(),ib.bit_count())>=2:
                        aa,bb=unpack(a),unpack(b)
                        validate(aa,bb,k,g,-1,T,0,'global',False)
                        best=T
                        answer=dict(A=aa,B=bb,isolated_A=unpack(ia<<lower),
                                    isolated_B=unpack(ib<<lower),lower=lower)
                for mode in range(4):
                    nxt=child((a,b,c,u,v),t+1,mode)
                    if nxt is None:
                        continue
                    covered=nxt[2][0]
                    gap=(covered^(covered+1)).bit_length()-1
                    future=(covered>>(t+1)&((1<<55)-1)).bit_count()
                    saturated=sum((counts[-1]>>(t+1)&((1<<80)-1)).bit_count() for counts in nxt[2:])
                    lo=max(1,(gap-1)//8)
                    score=3*(gap-t)+2*future-saturated//3+rng.randrange(noise)
                    for side in nxt[:2]:
                        score+=5*min(3,(isolated(side,radius)>>lo).bit_count())
                    children.append((score,rng.getrandbits(56),nxt))
            beam=[v[2] for v in heapq.nlargest(width,children)]
            t+=1
        if run%4==3 and answer:
            state=(0,0,(0,)*k,(0,)*g,(0,)*g)
            a,b=set(answer['A']),set(answer['B'])
            for t in range(max(a|b)+1):
                mode=(t in a)+2*(t in b)
                state=child(state,t,mode)
                if mode and t>=8 and rng.randrange(4)==0:
                    roots.append((t,state))
    if answer is None:
        raise RuntimeError('no witness found')
    return dict(K=k,g=g,radius=radius,width=width,rounds=rounds,examined=examined,N=best+2,**answer)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--width',type=int,default=96)
    cli.add_argument('--rounds',type=int,default=800)
    opt=cli.parse_args()
    for k,g,r in ((2,3,2),(2,3,4),(3,2,2),(3,2,4)):
        row=probe(k,g,r,opt.width,opt.rounds)
        Path(f'evidence/isolated_{k}_{g}_{r}.json').write_text(json.dumps(row)+'\n')
        print(k,g,r,row['N'],row['isolated_A'],row['isolated_B'],flush=True)
