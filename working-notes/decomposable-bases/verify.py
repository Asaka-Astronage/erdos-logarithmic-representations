"""Exact finite certificates for FULL_REPORT.md. Only the Python standard library is used."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod

def check_pair():
    potentials = dict(zip(
        ("000", "001", "002", "010", "011", "020", "100", "101", "102",
         "110", "111", "200", "201", "202"),
        (0, 0, 28, 28, 44, 32, 32, 32, 48, 64, 56, 100, 84, 84)))
    def value(word):
        return potentials["".join(map(str, word))]
    residuals = []
    for word in product(range(3), repeat=4):
        a,b,c,d = word
        w = a + 2*b + c
        if max(w,b+2*c+d) > 4 or any(2 in (x,y) and min(x,y)>0
                                       for x,y in zip(word,word[1:])):
            continue
        expr = (4*w-9)**2 + 2*(2*(a+b-d)-1)**2 - 60*a + 1 - 104*(w==0)
        residuals.append(value(word[1:])-value(word[:-1])-expr)
    assert len(residuals)==31 and min(residuals)==0
    assert (16*(1+4+1)+2*4*(1+1+1))//2==60
    print("pair potential:",len(residuals),"words, slack",min(residuals),max(residuals))

def check_other_tiles():
    slacks = []
    for x,y in product(range(5),range(3)):
        if x+2*y<=4:
            slacks.append(17*x+9*y-1+65*(x+2*y==0)-4*(2*x+3*y-4)**2)
    assert len(slacks)==9 and min(slacks)==0
    assert Q(32)-Q(11**2,4)==Q(7,4)
    assert Q(7,128)>=Q(1,65)>=Q(1,104)
    print("finite tiles:",len(slacks),"pairs incl. hole, minimum slack",min(slacks))
    print("holes, infinite / finite 3+ / pair:",Q(7,128),Q(1,65),Q(1,104))

def check_spectral_improvement():
    a = Q(3384, 3125)
    assert Q(1082886194, 10**9) > a
    assert 2 * Q(1, 3) * 264 > a * 120
    assert (1 + Q(11, 3)**2) / 104 > Q(1, 28)
    pair = (84 - (296 - 60 * (a - 1))**2 / (4 * 264)) / 104
    assert pair == Q(97831271, 2681250000) and pair > Q(1, 28)
    slope = Q(26, 5) * (a - 1)
    multi = (65 - (32 - slope)**2 / 16) / 65
    assert 3 * a / 2 < 2 and Q(17, 65) > Q(1, 24)
    assert multi == Q(2648725811, 63476562500) and multi > Q(1, 24)
    both = (32 - (12 - a)**2 / 4) / 32
    assert both > Q(1, 15) and 1 - a/4 > Q(1, 15)
    print("80-degree combination, pair / finite 3+ / infinite:", pair, multi, both)

def check_bulk_probes():
    bins = 32
    independent = Q(16) * Q(31, 32)**4 * prod(Q(bins-j, bins) for j in range(4))
    assert independent == Q(12453680685, 1073741824)
    assert 8 / independent < Q(69, 100) < Q(89, 100)**3
    maximum = Q(8, 3)
    assert 64 * (maximum-2) / maximum**4 == Q(27, 32)
    inflection = Q(10, 3)
    assert 64 * (8-3*inflection) / inflection**5 > -Q(1, 3)
    epsilon = Q(1, 1024)
    assert epsilon**3 / 8192 == Q(1, 2**43)
    assert 64 * Q(4, 3) * 2 * epsilon < 1
    print("separated four-pair probes, independent sum:", independent)
    print("saturation ratio bound:", 8 / independent, "; global maximum:", Q(27, 32))

def check_phase_and_window_moments():
    # A finite circle with four linear forms. All triple projections are bijections.
    modulus = 32
    arc = (-1, 0, 1)
    pair_counts = Counter((a+b) % modulus for a in arc for b in arc)
    masks = [tuple(mask) for size in range(1, 5) for mask in combinations(range(4), size)]
    totals = [0] * len(masks)
    for x,y,z in product(range(modulus), repeat=3):
        phases = (x,y,z,(x+y+z-modulus//2) % modulus)
        counts = [pair_counts[u] for u in phases]
        for i, mask in enumerate(masks):
            totals[i] += prod(counts[j] for j in mask)
    for mask,total in zip(masks, totals):
        k = len(mask)
        assert total == (modulus**(3-k) * len(arc)**(2*k) if k<=3 else 0)
    print("four separated probes: exact factorization of all 14 one-to-three projections; fourth zero")

    for length in (12,24,36):
        high = length // 3
        for window in range(length+1):
            square_sum = sum((6*j-2*window)**2 * comb(high,j)*comb(length-high,window-j)
                             for j in range(max(0,window-length+high),min(window,high)+1))
            variance = Q(square_sum,comb(length,window))
            assert variance == Q(8*window*(length-window),length-1)
    for window in range(1,40):
        moment = sum(comb(window,j)*2**(window-j)*(6*j-2*window)**4
                     for j in range(window+1))
        assert Q(moment,3**window) == 192*window**2-96*window
    assert Q(1,3)<Q(5,12)<Q(1,2)<Q(2,3)
    assert (8-4)*(4-2)*Q(1,4**2)==Q(1,2)
    # (2+sqrt(2))^2 >= 6+4*(7/5) > 32/3.
    assert Q(7,5)**2 < 2 and 6+4*Q(7,5)>Q(32,3)
    for denominator in range(1,41):
        for numerator in range(2*denominator,8*denominator+1):
            m = Q(numerator,denominator)
            g = (9*m-16)/m**2-1
            assert g-Q(1,4)==(4-m)*(5*m-16)/(4*m**2)
            assert max(0,g-Q(1,4))<=max(0,4-m)/16
            assert Q(17,64)-g == (9*m-32)**2/(64*m**2)
    assert Q(256)*3/4 == 192
    assert Q(3,1)**2-5==4 and Q(36,1)*Q(1,9)==4
    print("all-character bound: factorization and constant 192 verified")
    print("balanced-block variance, independent fourth moments, phase and stability constants verified")

def check_residue_filter():
    # Exact finite Laurent-polynomial coefficients for the Parseval step in (U1).
    points = (0,1,4,6,11,18,21)
    root_radius = Q(7,8)
    site = {n:root_radius**n for n in points}
    pair = Counter()
    for a in points:
        for b in points:
            pair[a+b] += site[a]*site[b]
    def corr(values, h):
        return sum(t*values.get(n+h,0) for n,t in values.items())
    for q in (1,2,5,11):
        for length in (2,4,7):
            def low_pass(values):
                return sum((length-abs(j))*corr(values,j*q)
                           for j in range(1-length,length))/length**2
            high_fourth = corr(pair,0)-low_pass(pair)
            high_second = corr(site,0)-low_pass(site)
            assert high_fourth*(1-Q(1,length)) >= high_second**2
            moving_energy = sum((sum(pair.get(n+j*q,0) for j in range(length))/Q(length))**2
                                for n in range(-(length-1)*q,max(pair)+1))
            assert moving_energy == low_pass(pair)
    print("residue filter: rational Parseval and high-frequency Cauchy bound in all 12 cases")

def check_shapes():
    for mask in range(1<<8):
        seq=[i for i in range(8) if mask & (1<<i)]
        sums=Counter(a+b for a in seq for b in seq)
        diffs=Counter(a-b for a in seq for b in seq)
        for k in range(1,6):
            shapes=Counter(tuple(x-row[0] for x in row) for row in combinations(seq,k))
            reflected=lambda p:tuple(p[-1]-x for x in reversed(p))
            assert sum(comb(n,k) for n in sums.values())==sum(v*shapes[reflected(p)] for p,v in shapes.items())
            assert sum(comb(n,k) for n in diffs.values())==sum(v*v for v in shapes.values())
    print("reflection identities: all 256 subsets, k=1..5")

def check_cyclic():
    for q in (3,9):
        survivors=[]
        for mask in range(1<<q):
            points=[a for a in range(q) if mask & (1<<a)]
            counts=Counter((a+b)%q for a,b in combinations(points,2))
            if counts[0]%3 and all((counts[t]-counts[0])%3==0 for t in range(q)):
                survivors.append((len(points),counts[0]%3))
        assert survivors==[(q,1)]
    for k in range(1,30):
        assert pow(2,3**(k-1),3**k)==3**k-1
    print("cyclic obstruction: exhaustive groups of orders 3 and 9; exponent check k=1..29")

def check_model():
    for power in range(5):
        factorial=lambda n: prod(n-j for j in range(power))
        expected=(2*factorial(1)+factorial(4))*Q(1,3)
        assert expected==(1,2,4,8,8)[power]
    assert sum(Q(n*n*p,3) for n,p in [(2,2),(8,1)])==24
    k,p=3,6
    word=[4 if t==0 else 1 for row in product(range(3),repeat=k) for t in row]
    q=len(word)
    length=p*q
    low=[j*q for j in range(p)]
    high={n for n in range(3*length,6*length) if (n//q)%p<word[n%q]}
    for n in range(4*length,6*length):
        assert sum(n-a in high for a in low)==word[n%q]
    print("factorial endpoint moments and three-scale window checked; length",2*length)
    # pi > 3 suffices for all comparisons using the deliberately coarser bound 16/3.
    assert Q(1740463,10**6)*7>Q(16,3)
    assert Q(1258883,10**6)**2*8>Q(16,3)
    print("density-bound comparisons verified by rational arithmetic")

if __name__=="__main__":
    check_pair()
    check_other_tiles()
    check_spectral_improvement()
    check_bulk_probes()
    check_phase_and_window_moments()
    check_residue_filter()
    check_shapes()
    check_cyclic()
    check_model()
