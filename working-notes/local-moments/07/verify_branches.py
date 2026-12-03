"""Integer certificate checking, independent of the discovery LP and its sparse matrices."""
from itertools import combinations
from pathlib import Path
import json

def admissible_prefixes(n):
    # Store positive elements as sorted tuples. A newly adjoined point must
    # avoid sums of two distinct existing positive points.
    levels=[[()]]
    for t in range(1,n+1):
        prev=levels[-1]
        levels.append(prev+[a+(t,) for a in prev if all(x+y!=t for x,y in combinations(a,2))])
    return levels

def encode(a):
    return sum(1<<(i-1) for i in a)

def check_one(data,levels,known):
    j,b,n,m=(data[k] for k in ('j','b','n','m'))
    fixed=dict(data.get('fixed',[]))
    assert j not in fixed and all(v==known.get(i) for i,v in fixed.items())
    assert n==24 and m==9 and j in range(1,5) and b in (0,1)
    rows={}
    for s in range(j,n+1):
        atoms=[]
        for a in levels[s]:
            if (j in a)!=b or any((i in a)!=v for i,v in fixed.items() if i<=s): continue
            aset={0,*a}
            r=sum(s-i in aset for i in aset)
            if int(s>=m)<=r<=3: atoms.append(encode(a))
        rows[s]=atoms
    allowed_before=sum(map(len,rows.values()))
    for s,mask,value in data['steps']:
        assert 1<=mask.bit_count()<=2 and 0<=value==(value&mask) and mask.bit_length()<=s
        assert all((a&mask)!=value for a in rows[s])
        for t in rows:
            if t>=mask.bit_length():
                rows[t]=[a for a in rows[t] if a&mask!=value]
    if 'empty' in data:
        assert not rows[data['empty']]
        return (allowed_before, sum(map(len,rows.values())),len(data['steps']),'empty '+str(data['empty']))
    coeff={}
    assert [s for s,_ in data['dual']]==list(rows)
    for s,q in data['dual']:
        poly={int(c):v for c,v in q.items()}
        for c,v in poly.items():
            assert type(v) is int and c>=0 and c.bit_count()<=2 and c.bit_length()<=s
            coeff[c]=coeff.get(c,0)+v
        # Evaluate using the active monomials of each set, including its constant.
        for a in rows[s]:
            bits=[1<<i for i in range(s) if a>>i&1]
            value=poly.get(0,0)+sum(poly.get(x,0) for x in bits)
            value+=sum(poly.get(x|y,0) for x,y in combinations(bits,2))
            assert value>=0
    constant=coeff.pop(0)
    assert constant<0 and not any(coeff.values())
    return allowed_before,sum(map(len,rows.values())),len(data['steps']),constant

def verify_branches():
    levels=admissible_prefixes(24)
    known={}
    names=['1_1','2_1_-1','3_1_-1','4_0_-1_-2_-3','4_1_-1_-2_-3']
    excluded=set()
    for tag in names:
        data=json.loads(Path('branch_9_24_'+tag+'.json').read_text())
        result=check_one(data,levels,known)
        j,b=data['j'],data['b']
        assert (j,b) not in excluded
        excluded.add((j,b));known[j]=1-b
        print(f'branch X{j}={b}: initial atoms, final atoms, support steps, contradiction = {result}')
    assert (4,0) in excluded and (4,1) in excluded
    for m in [6,7,8,9]:
        a={0,3,6,7,8,17,18,19}
        assert all(int(s>=m)<=sum(s-i in a for i in a)<=3 for s in range(1,24))
    print('positive control: one integer set satisfies every prefix through 23 for M=6,7,8,9')
    triples=list(combinations(range(1,25),3))
    special=[(a,b,c) for a,b,c in triples if a<=4 or a+b==c]
    print('sufficient cubic coordinates:',len(special),'of',len(triples))
    return len(special)
if __name__=='__main__':verify_branches()
