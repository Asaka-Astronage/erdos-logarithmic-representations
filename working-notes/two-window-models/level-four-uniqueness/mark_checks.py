"""Check the simple-pole reduction, point counts and incomplete exponent windows."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import isqrt
from random import Random
from geometry import BinaryField


def experiment(k, exhaustive=False):
    q, f = 2**k, BinaryField(2*k)
    m = f.m
    def mul(a,b):
        return f.powers[(f.logs[a]+f.logs[b])%m] if a and b else 0
    def div(a,b):
        return mul(a,f.powers[-f.logs[b]%m])
    def trace(a):
        return a ^ f.powers[f.logs[a]*q%m] if a else 0
    def tracebit(a):
        return bits[a]
    scalars = [0]+[x for x in f.powers if trace(x)==0]
    bits = {}
    for a in scalars:
        x, total = a, 0
        for _ in range(k):
            total ^= x
            x = mul(x,x)
        bits[a] = total
    theta = next(z for z in f.powers if trace(z)==1)
    nu = mul(theta,theta)^theta
    line = [i for i,z in enumerate(f.powers) if trace(z)==1]
    split = {(a+b)%m for a,b in combinations_with_replacement(line,2)}
    if exhaustive:
        lists = ((0,*rest) for rest in combinations(range(1,m),2))
    else:
        lists = [tuple(Random(140+k).sample(range(m),5))]
    tested = good_count = bad_count = reduced = 0
    window_min = m
    window_max = 0
    for exps in lists:
        v = [f.powers[j] for j in exps]
        d = next(d for d in f.powers if all(trace(mul(a,d)) for a in v))
        directions = [mul(a,d) for a in v]
        indices = [trace(y) for y in directions]
        slopes = [y ^ mul(theta,b) for y,b in zip(directions,indices)]
        for s in scalars:
            origin = mul(theta,s)
            poles, coeff = [], []
            for y,p,r in zip(directions,indices,slopes):
                intercept = mul(y,origin)
                S = trace(intercept)
                pole = div(1^S,p)
                T_at_pole = (intercept ^ mul(theta,S)) ^ mul(r,pole)
                root_arg = T_at_pole ^ nu
                root = f.powers[(f.logs[root_arg]*(q//2))%m] if root_arg else 0
                poles.append(pole)
                coeff.append(div(root,p)^div(r,mul(p,p)))
            if 0 in coeff or len(set(poles))!=len(poles):
                bad_count += 1
                continue
            good_count += 1
            hist = Counter()
            for t in scalars:
                if t in poles:
                    continue
                z = mul(d,origin ^ t)
                flag = [1-tracebit(div(c,t^pole)) for c,pole in zip(coeff,poles)]
                actual = [int(bool(z and (f.logs[z]+j)%m in split)) for j in exps]
                assert flag == actual
                reduced += len(v)
                hist[sum((1-value)<<i for i,value in enumerate(flag))] += 1
            # Extend to the full nonsingular domain for each partial character.
            for mask in range(1,1<<len(v)):
                h = mask.bit_count()
                character_sum = sum((-1)**((word&mask).bit_count())*n for word,n in hist.items())
                assert abs(character_sum)<=isqrt(4*(h-1)**2*q)+1+len(v)-h
        enc = [sum((int((x+e)%m in split)<<i) for i,e in enumerate(exps)) for x in range(m)]
        wanted = (1<<len(v))-1
        length = m//4
        count = enc[:length].count(wanted)
        for x in range(m):
            window_min = min(window_min,count)
            window_max = max(window_max,count)
            count += (enc[(x+length)%m]==wanted)-(enc[x]==wanted)
        tested += 1
    print(f'q={q} multiplier_lists={tested} regular_lines={good_count} '
          f'exceptional_lines={bad_count} individual_trace_checks={reduced} '
          f'all_split_in_quarter_period_minmax={window_min},{window_max}')


if __name__ == '__main__':
    for k in (2,3,5,6,7):
        experiment(k,exhaustive=k<=3)
