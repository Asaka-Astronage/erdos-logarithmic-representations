"""Two high bands, tested against every possible individual low point in one period."""
from array import array
from collections import Counter
from itertools import combinations
from random import Random
from geometry import BinaryField


def high_window(k, seed):
    q = 2**k
    f = BinaryField(2*k)
    m = f.m
    line = [a for a in range(m) if f.powers[a] ^ f.powers[a*q % m] == 1]
    rng = Random(seed)
    rng.shuffle(line)
    red, blue = line[:2*q//3], line[2*q//3:]
    # Offsets from the two high centers B and 2B. Red has four lifts,
    # blue one lift. A common fixed digit is tested here as a finite variant.
    detector = {3*m+c for c in blue}
    saturated = {3*m+a+b for a,b in combinations(red,2)}
    assert len(saturated) == len(red)*(len(red)-1)//2
    hits = array('H',[0])*m
    for n in saturated:
        for y in detector:
            x = n-y
            if 0 <= x < m:
                hits[x] += 1
    exceptional = set(line) | {0}
    assert not any(hits[x] for x in exceptional)
    outside_hist = Counter(hits[x] for x in range(m) if x not in exceptional)
    # Every integer below 4**k splits into the even/odd binary digit places.
    even = {sum(((j>>i)&1) * 4**i for i in range(k)) for j in range(q)}
    low = even | {2*x for x in even}
    assert {a+2*b for a in even for b in even} == set(range(m+1))
    outside_low = {x for x in low-exceptional if x<m}
    # Deleting a red point can remove one pair at many rows.
    # Retain only rows whose four actual complementary pairs still exist.
    removed = {(a,0) for a in red[:max(1,q//40)]}
    after = {3*m+a+b for a,b in combinations(red,2)
             if all((a,j) not in removed and (b,3-j) not in removed for j in range(4))}
    for rows,label in ((saturated,'original'),(after,'after_deletion')):
        multiplicity = Counter(x+y for x in outside_low for y in detector)
        occupied = [v for n,v in multiplicity.items() if n in rows]
        energy = sum(v*v for v in multiplicity.values())
        assert energy <= len(outside_low)*(len(detector)+len(outside_low)-1)
        print(f'q={q} {label} lows={len(outside_low)} detector={len(detector)} '
              f'four_rows={len(rows)} five_or_more={len(occupied)} '
              f'incidences={sum(occupied)} mixed_energy={energy}')
    print(f'q={q} test_all={m} outside={sum(outside_hist.values())} '
          f'missed_outside={outside_hist[0]} outside_hit_range='
          f'{min(outside_hist)},{max(outside_hist)} deleted_high_points={len(removed)}')
    if k==9:
        def digit_pair_count(n):
            count = 1
            while n:
                n, digit = divmod(n,4)
                if digit==3:
                    return 0
                if digit==1:
                    count *= 2
            return count
        def in_even_slots(n):
            while n:
                n,digit = divmod(n,4)
                if digit > 1:
                    return False
            return True
        def in_basis(n):
            return in_even_slots(n) or (n%2==0 and in_even_slots(n//2))
        def true_r(n):
            twice = (n%2==0 and in_even_slots(n//2))
            return (2 + digit_pair_count(n) + (digit_pair_count(n//2) if n%2==0 else 0)
                    - 2*(int(in_even_slots(n)) + int(twice)) + int(n==0))
        assert all(true_r(n)==sum(in_basis(a) and in_basis(n-a) for a in range(n+1))
                   for n in range(128))
        B = 10*m
        high_points = {B+a+j*m for a in red for j in range(4)} | {2*B+y for y in detector}
        print('unmodified_digit_basis high_package',len(high_points),
              'missing',sum(not in_basis(a) for a in high_points),
              'tested_F',len(saturated),'true_r_at_least_10_in_F',
              sum(true_r(2*B+n)>=10 for n in saturated))
        examples = [[0],[0,1,3,5],[0,1,2,5,8,11],
                    [0,1,2,4,5,7,11,16,19,24,32,40,45,53],
                    [0,1,3,4,5,6,10,15,17,23,31,39,47,55,63]]
        for cap,(n,A) in enumerate(zip((0,5,12,55,69),examples),1):
            rep = Counter(a+b for a in A for b in A)
            assert all(1<=rep[j]<=cap for j in range(n+1))
            bad = set(A)-exceptional
            hot = saturated & {x+y for x in bad for y in detector}
            print(f'known_prefix={n} cap={cap} external_lows={len(bad)} '
                  f'witnessed_high_targets={len(hot)}')


if __name__ == '__main__':
    for degree in (6,7,8,9):
        high_window(degree,14)
