"""Check the combinatorics of overlapping sum matchings and vertex-disjoint certificates."""
from collections import Counter, defaultdict
import itertools
import json
import random


def inspect(S,k,lo,hi,T):
    pairs=defaultdict(list)
    for a,b in itertools.combinations(sorted(S),2):
        pairs[a+b].append((a,b))
    labels={n:{x for ab in ps for x in ab} for n,ps in pairs.items() if lo<=n<=hi}
    overlap=0
    for n,m in itertools.combinations(labels,2):
        common=labels[n]&labels[m]
        triples=[{z,n-z,m-z} for z in common]
        assert all(len(tr)==3 and tr<=S for tr in triples)
        degree=Counter(z for tr in triples for z in tr)
        assert max(degree.values(),default=0)<=3
        touched=set();match=0
        for tr in triples:
            if not tr&touched:match+=1;touched|=tr
        assert len(triples)<=9*match
        overlap=max(overlap,len(common))
    rich={n:v for n,v in labels.items() if len(pairs[n])>=k}
    R=max((len(v) for v in rich.values()),default=1)
    J=max(Counter(z for vs in rich.values() for z in vs).values(),default=1)
    losses={max(pair) for n in rich for pair in pairs[n]}
    clean=set();target=[]
    for t in T:
        for u,v in pairs[t]:
            if not {u,v}&clean:
                target.append((u,v));clean|={u,v};break
    certificates=[]
    for uv in target:
        if not set(uv)&losses:continue
        n=next(n for n in rich if any(max(pr) in uv for pr in pairs[n]))
        certificates.append(set(uv)|rich[n])
    used=set();count=0
    for w in certificates:
        if not w&used:count+=1;used|=w
    assert len(certificates)<=count*(R+2)*(1+R*J)
    return len(rich),len(certificates),count,overlap


def conditional_toy():
    # Condition on a fixed initial cell. The other cells are independently empty or uniform.
    low={1}
    later=[(4,5),(9,11),(16,18),(25,28),(36,39),(49,52)]
    cases=0;rich=0;killed=0
    for seq in itertools.product(*[(None,)+c for c in later]):
        s=low|{a for a in seq if a is not None}
        a,b,c,d=inspect(s,2,16,85,[17,18,19,20,21,22,23,24,25,26,27,28])
        cases+=1;rich+=a;killed+=b
    return dict(conditional_realizations=cases,total_rich=rich,killed_witnesses=killed)


if __name__=='__main__':
    print(json.dumps(conditional_toy()))
    for seed in range(9):
        rng=random.Random(90211+seed)
        S={rng.randrange(j*j,(j+1)**2) for j in range(1,25) if rng.randrange(7)}
        result=inspect(S,2+seed%3,80,850,range(255,355))
        print(json.dumps(dict(seed=seed,vertices=len(S),rich_and_certificate_statistics=result)))
