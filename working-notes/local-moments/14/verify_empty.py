"""Independent integer checks on the phase cells for joint target sets."""
from fractions import Fraction
from collections import Counter


def targets(k, start):
    base = {start} | {start+(1<<i) for i in range(start.bit_length())}
    return {mul * factor * j for mul in (1,2) for j in base
            for factor in (*range(1,2*k+2,2),2*k+2)}


def classify(k, start):
    wanted = sorted(targets(k,start))
    n = max(wanted)
    assert n <= 8*(k+1)*start
    assert len(wanted) <= 2*(k+2)*(start.bit_length()+1)
    # Sweep all phase cells of [0,1/2]. Reflection accounts for the other half.
    # An atom at a cutpoint remains available on an adjacent open interval.
    changes = {}
    for i in range(1,n+1):
        for j in range(i):
            for edge,enter in ((2,True),(3,False)):
                x=Fraction(5*j+edge,5*i)
                if x>=Fraction(1,2):
                    break
                changes.setdefault(x,[]).append((enter,i))
            if 2*j>i:
                break
    possible=set()
    reasons=Counter()
    for boundary in sorted({Fraction(0)} | changes.keys()):
        for enter,i in changes.get(boundary,[]):
            if enter:
                possible.add(i)
            else:
                possible.remove(i)
        # A positive pair may be diagonal. Allow every possible pair even when
        # these pairs cannot coexist. If no pair exists, the root partner is forced.
        forced={0}
        for s in wanted:
            if any(a<=s//2 and s-a in possible for a in possible):
                continue
            if s not in possible:
                reasons['uncovered']+=1
                break
            forced.add(s)
        else:
            assert any(sum(s-a in forced for a in forced)>k for s in wanted)
            reasons['forced upper violation']+=1
    print(f'Empty row K={k}, M={start}, |S|={len(wanted)}, N={n}: '
          f'{sum(reasons.values())} angle cells excluded directly, {dict(reasons)}.')


def sidon_control():
    # Three scales, including coprime adjacent targets, one explicit angle.
    wanted=[10007,10008,1000003,10**7+11]
    # Choose targets instead near multiples of 101 to ensure both mirror ends
    # have room in the open arc, keeping the coprime consecutive pair.
    wanted=[101*(s//101)+(i%2) for i,s in enumerate(wanted)]
    points={0}
    for s in wanted:
        for i in range(s//4+1,s//3):
            if not all(202<5*(v%101)<303 for v in (i,s-i)):
                continue
            candidate=points|{i,s-i}
            if len(candidate)!=len(points)+2:
                continue
            sums=Counter(a+b for a in candidate for b in candidate if a<=b)
            if max(sums.values())==1 and all(v not in sums for v in wanted if v>s):
                break
        else:
            raise ArithmeticError('no greedy Sidon candidate')
        points=candidate
    ordered=Counter(i+j for i in points for j in points)
    assert max(ordered.values())<=2 and all(ordered[s]==2 and s not in points for s in wanted)
    print(f'Sidon control, phase 1/101, targets {wanted}, points {sorted(points)}; all sums checked.')


def verify():
    for k,start in [(2,3),(3,5),(3,8),(4,5)]:
        classify(k,start)
    sidon_control()


if __name__=='__main__':
    verify()
