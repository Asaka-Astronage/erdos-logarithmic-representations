"""有限例の再現用。標準ライブラリのみ。引数なしは旧稿の検算。"""

from collections import Counter, defaultdict
from itertools import combinations
from math import ceil, exp, gcd, log, log2, prod
from random import Random
from sys import argv
from time import process_time


def entropy(counts):
    total = sum(counts)
    return sum((n / total) * log(total / n) for n in counts if n)


def pairs(a, b, modulus=None):
    if modulus is None:
        return Counter(x + y for x in a for y in b)
    return Counter((x + y) % modulus for x in a for y in b)


def energy(counts):
    return sum(n * n for n in counts.values())


def rounded_and_crt():
    N = 6
    rounded_count = crt_count = 0
    min_slack = float("inf")
    for size in range(1, N + 1):
        for a in combinations(range(N), size):
            for b in combinations(range(-2, 7), size):
                K = max(pairs(a, b).values())
                for image in {b, b[::-1]}:
                    for q in (1, 2, 3, 6):
                        M = N // q
                        classes = defaultdict(list)
                        for y, by in zip(a, image):
                            classes[by // q - y // q].append(y // q)
                        upper = [x // q for x in a]
                        diff = Counter()
                        for targets in classes.values():
                            plus = pairs(upper, targets, M)
                            minus = pairs(upper, [-t for t in targets], M)
                            assert energy(plus) == energy(minus)
                            assert max(plus.values()) <= 2 * (2 * q - 1) * K
                            assert energy(minus) <= 2 * (2 * q - 1) * K * size * len(targets)
                            diff.update(minus)
                        bound = log(4 * K * N / size**2) + entropy([len(v) for v in classes.values()])
                        deficit = log(M) - entropy(diff.values())
                        assert deficit <= bound + 1e-12
                        if max(abs(y - by) for y, by in zip(a, image)) <= q:
                            assert deficit <= log(12 * K * N / size**2) + 1e-12
                        rounded_count += 1

                    sizes = [exp(entropy(Counter(x % d for x in a).values())) for d in (2, 3)]
                    lhs = prod(1 + (d - t)**2 / (t*t*(d-1)) for d, t in zip((2, 3), sizes))
                    shift = [by - y for y, by in zip(a, image)]
                    rhs = 2 * N * K / size**2 * exp(entropy(Counter(shift).values()))
                    assert lhs <= rhs + 1e-10
                    if all(0 <= v < N for v in image):
                        K_cyc = max(pairs(a, image, N).values())
                        rhs = N * K_cyc / size**2 * exp(entropy(Counter(t % N for t in shift).values()))
                        assert lhs <= rhs + 1e-10
                        min_slack = min(min_slack, log(rhs / lhs))
                        crt_count += 1
    print("rounding (q included), integer CRT, cyclic CRT, min cyclic log slack:",
          rounded_count, rounded_count // 4, crt_count, round(min_slack, 12))


def window():
    P, tau = 2**14, 0.5
    p, Q = int(tau * P / 2), 2**ceil(log2(128 / tau**4))
    width = P // Q
    atoms = [0, P//2-1]
    f = [P * sum((x - t) % P < p for t in atoms) / (p * len(atoms)) for x in range(P)]
    W = [P * max(0, p-min(h, P-h)) / p**2 for h in range(P)]
    histogram = pairs(atoms, [-t for t in atoms], P)
    window_average = [sum(W[b:b+width]) / width for b in range(0, P, width)]
    difference_expectation = sum(n * W[h] for h, n in histogram.items()) / len(atoms)**2
    assert abs(difference_expectation - sum(x*x for x in f) / P) < 1e-12
    assert abs(sum(W) / P - 1) < 1e-12
    error = max(abs(w-window_average[h//width]) for h, w in enumerate(W))
    assert error <= P**2 / (p**2 * Q) <= tau**2 / 8
    cells = Counter()
    for h, count in histogram.items():
        cells[h//width] += count
    tv = 0.5 * sum(abs(cells[b] / len(atoms)**2 - 1/Q) for b in range(Q))
    kl = log(Q) - entropy(cells.values())
    assert tv >= tau**3 / 32 and kl >= 2*tv**2
    print("window P,p,Q; E_nu W, coarse error, TV, KL:",
          P, p, Q, difference_expectation, round(error, 8), round(tv, 8), round(kl, 8))


def old_endpoint():
    for s in range(1, 8):
        q = 2**s
        N = q*q
        a = [1 + q*x for x in range(q)]
        b = [1 + (q+1)*x for x in range(q)]
        assert all(x < N for x in a) and max(y-x for x, y in zip(a, b)) == q-1
        assert max(pairs(a, b, N).values()) == 1
        assert len(pairs(a, b, N)) == N
        aa, bb = a + [x+N for x in a], b + [y+N for y in b]
        counts = pairs(aa, bb)
        assert max(counts.values()) == 2 and all(counts[n] for n in range(N+2, 2*N+2))
        good = sum(2*(x ^ 1).bit_count() <= s for x in a)
        assert 2*good >= q
        if s in (2, 5, 7):
            print("old endpoint s, #ball, #A, extended K:", s, good, q, max(counts.values()))


def curve(q):
    # q=49 は u^2=3。射影座標は 1,theta,theta^2、theta^3=2。
    def times(x, y):
        a, b, c, d = x % 7, x // 7, y % 7, y // 7
        return (a*c + 3*b*d) % 7 + 7*((a*d+b*c) % 7)

    mul = [[times(x, y) for y in range(q)] for x in range(q)]
    inv = [0] + [mul[x].index(1) for x in range(1, q)]

    def add(*xs):
        return sum(x % 7 for x in xs) % 7 + 7*(sum(x // 7 for x in xs) % 7)

    def norm(a, b, c):
        scalar = inv[a or b or c]
        return (mul[a][scalar], mul[b][scalar], mul[c][scalar])

    def multiply(x, y):
        a, b, c = x
        d, e, f = y
        return norm(add(mul[a][d], mul[2][add(mul[b][f], mul[c][e])]),
                    add(mul[a][e], mul[b][d], mul[2][mul[c][f]]),
                    add(mul[a][f], mul[b][e], mul[c][d]))

    D = [(1, x, 0) for x in range(q)] + [(0, 1, 0)]
    M = q*q + q + 1
    for gamma in D:
        logs = {}
        point = (1, 0, 0)
        while point not in logs:
            logs[point] = len(logs)
            point = multiply(point, gamma)
        if len(logs) == M:
            break
    assert len(logs) == M
    line = [logs[t] for t in D]
    difference = pairs(line, [-x for x in line], M)
    assert difference[0] == q+1 and all(difference[x] == 1 for x in range(1, M))
    for m in range(1, M+1):
        if M % m == 0:
            assert energy(Counter(x % m for x in line)) == q + M//m
    C = {(-x) % M for x in line} | {logs[(0, 0, 1)]}
    for x in range(q):
        x7 = 1
        for _ in range(7):
            x7 = mul[x7][x]
        for a in (1, 2):
            C.add(logs[(1, x, mul[a][x7])])
    counts = pairs(C, C, M)
    assert len(counts) == M and max(counts.values()) <= 422
    print("curve q, M, #C, min r, max r, #generators on D:",
          q, M, len(C), min(counts.values()), max(counts.values()), sum(gcd(x,M)==1 for x in line))
    return M, C


def neighbours():
    M, C = curve(7)
    T, E = curve(49)
    indices = [1, 7, 49]
    assert all((-x) % M in C and (-x) % T in E for x in indices)
    sums = Counter((M+(-x) % M) + (T+x % T) for x in indices)
    assert sums == {2*M+T: 3}
    print("neighbour signs +,-; predicted sum and tested subfamily:", dict(sums))


def entropy_peaks():
    seed = {1, 2, 5, 9, 14, 20, 27}
    pieces = [seed, *({2*r-x for x in seed if x <= r} for r in (2,4,8,16,32))]
    union = set.union(*pieces)
    counts = pairs(union, union)
    assert energy(counts)**0.25 <= sum(energy(pairs(t,t))**0.25 for t in pieces) + 1e-10
    for r in (2,4,8,16,32):
        assert counts[2*r] >= sum(x <= r for x in seed)
    norm = len(union)**2
    conditional = sum(v*log(v) for v in counts.values())/norm
    assert conditional <= log(energy(counts)/norm) + 1e-12
    last = 2
    while counts[last+1] > 0:
        last += 1
    covered = [counts[n] for n in range(2, last+1)]
    uniform_sum = sum(log(r) for r in covered) / len(covered)
    assert uniform_sum <= 0.5*log(sum(r*r for r in covered)/len(covered)) + 1e-12
    print("finite reflection: uniform sums 2 through", last, "average log r:", round(uniform_sum, 8))
    print("finite reflection: #union, r(64), H(pair|sum), energy/size^2:",
          len(union), counts[64], round(conditional, 8), round(energy(counts)/norm, 8))


def lookahead():
    from itertools import product
    p, k, Q = 2, 2, 4
    count = 0
    for ell in range(k+1):
        maps = [f for f in product(range(Q), repeat=Q)
                if all((t-u) % (p**(i+ell)) or (f[t]-f[u]) % (p**i) == 0
                       for t in range(Q) for u in range(Q) for i in range(k-ell+1))]
        for f in maps:
            a = [Q*t+v for t,v in enumerate(f)]
            for g in maps:
                b = [Q*t+v for t,v in enumerate(g)]
                K = max(pairs(a,b).values())
                s = ceil(log2(2*max(abs(x-y) for x,y in zip(f,g))+1))
                assert 4*K >= 1 + 0.5 * 2**(-ell) * max(0,k-ell-s)
                count += 1
    print("lookahead (ell,f,g) checked:", count)


def quartic_checks():
    from cmath import exp as cexp, pi
    from itertools import product

    n, size = 3, 8
    largest = 0.0
    checked = 0
    for weights in product(range(3), repeat=size):
        mass = sum(weights)
        if not mass:
            continue
        bias = [
            abs(sum(w for x, w in enumerate(weights) if x & (1 << j)) / mass - 0.5)
            for j in range(n)
        ]
        conv = [sum(weights[x] * weights[(x-h) % size] for x in range(size)) for h in range(size)]
        numerator = size * sum(t*t for t in conv)
        if numerator != mass**4:
            ratio = sum(b**4 for b in bias) / log(numerator / mass**4)
            largest = max(largest, ratio)
            assert ratio <= 250
        else:
            assert not any(bias)
        checked += 1
    for n in range(2, 8):
        size = 1 << n
        lambdas = [(-1)**j/(j+3) for j in range(n)]
        f = [prod(1 + a*(-1)**((x >> j) & 1) for j,a in enumerate(lambdas)) for x in range(size)]
        fourier = [sum(v * cexp(-2j*pi*k*x/size) for x,v in enumerate(f))/size for k in range(size)]
        from math import cos, sin
        factor = [prod((cos(pi*(1 << j)*k/size)**2 + a*a*sin(pi*(1 << j)*k/size)**2)**0.5
                       for j,a in enumerate(lambdas)) for k in range(size)]
        assert max(abs(abs(v)-w) for v,w in zip(fourier, factor)) < 1e-12
        assert sum(abs(v)**(4/3) for v in fourier) <= prod(1+12*abs(a)**(4/3) for a in lambdas)
    print("quartic weighted laws, max ratio (uniform excluded), Fourier lengths:",
          checked, round(largest, 9), "2..7 bits")
    for n in (4, 7, 9):
        size = 1 << n
        lam = n**(-0.25)
        w = [((1-lam)/2)**x.bit_count()*((1+lam)/2)**(n-x.bit_count()) for x in range(size)]
        S = size * sum(sum(a*w[(x-h)%size] for x,a in enumerate(w))**2 for h in range(size))
        assert S <= (1+lam**4)**n <= exp(1)
        print("iid finite collision n, S, parity bound:", n, round(S, 9), round((1+lam**4)**n, 9))


def quadratic_block(prime):
    width = 1 << (prime-1).bit_length()
    best = []
    for shift in range(prime):
        for parity in (0, 1):
            graph = []
            for i in range(parity, (prime+1)//2, 2):
                residue = (i*i+shift) % prime
                if residue < width//2:
                    graph.append(width*i+residue)
            if len(graph) > len(best):
                best = graph
    assert len(best) > width/8
    return width, best


def guarded_scales():
    ga = [sum(((x >> j) & 1)*4**j for j in range(4)) for x in range(16)]
    gb, ia, jb, z = [2*x for x in ga], (0,1,4,5), (0,2,8,10), 184
    for w in (ga, gb):
        baseline = {(u+c)%256 for u in w for c in (0,1)}
        extra = {(z+u+c)%256 for u in w for c in (0,1)}
        double = {(2*z+c)%256 for c in (0,1)}
        assert baseline.isdisjoint(extra | double) and extra.isdisjoint(double)
    assert {2,3}.isdisjoint(ia) and {0,1}.isdisjoint({2+x for x in jb})
    for prime in (3, 5, 7, 11, 23, 47):
        width, graph = quadratic_block(prime)
        modulus = width**2
        assert max(pairs(graph, range(width), modulus).values()) == 1
        assert max(pairs(graph, range(0, modulus, width), modulus).values()) == 1
        assert max(pairs(graph, graph, modulus).values()) <= 2

    base_a = base_b = [0]
    extra_a, extra_b = [], []
    m = 1
    for j, (Q,prime) in enumerate(((2,7),(1,3)), 1):
        p, graph = quadratic_block(prime)
        D = 16*m*Q*Q*p*p
        size = 256*D
        hs = sorted((v+7+j)%(p*p) for v in graph)
        added_a = [z*D + 16*m*(Q*Q*h+Q*x) + 2*m + u for h in hs for x in range(Q) for u in base_a]
        added_b = [z*D + 16*m*(Q*Q*h+(Q+1)*x) + v for h in hs for x in range(Q) for v in base_b]
        left_tag = [m*tag+u for tag in ia for u in base_a]
        right_tag = [m*tag+v for tag in jb for v in base_b]
        low_a = [16*m*(Q*Q*p*i+Q*x)+u for i in range(p) for x in range(Q) for u in left_tag]
        low_b = [16*m*(Q*Q*i+x)+v for i in range(p) for x in range(Q) for v in right_tag]
        base_a = [g*D+x for g in ga for x in low_a]
        base_b = [g*D+x for g in gb for x in low_b]
        extra_a += added_a
        extra_b += added_b
        a, b = sorted(base_a+extra_a), sorted(base_b+extra_b)
        assert len(a) == len(b) and all(x<y for x,y in zip(a,a[1:])) and all(x<y for x,y in zip(b,b[1:]))
        assert a[-len(added_a):] == added_a and b[-len(added_b):] == added_b
        assert max(abs(v-u) for v,u in zip(added_b,added_a)) < 16*m*Q
        assert abs(b[-len(added_b)-1] - a[-len(added_a)-1]) >= 84*D
        if j == 1:
            # 基礎同士は [0,size) に各 1。残る三種類は全対を直接加算する。
            counts = bytearray([1])*size + bytearray(size)
            for left,right in ((base_a,extra_b),(extra_a,base_b),(extra_a,extra_b)):
                for x in left:
                    for y in right:
                        counts[x+y] += 1
            assert min(counts[:size]) == 1 and max(counts) == 3
            assert Counter(counts) == exact_guarded_counts(((Q,prime),))
            print("guard first stage: N, tested all, actual peak, #added:",
                  size, max(counts), len(added_a))
        else:
            rng = Random(2828)
            probes = set()
            for _ in range(90):
                probes.update((rng.choice(added_a)+rng.choice(added_b), rng.choice(extra_a)+rng.choice(base_b),
                               rng.choice(base_a)+rng.choice(extra_b), rng.randrange(2*size)))
            # 旧新の両向き、さらに旧段の二表現が等号を与える和も必ず調べる。
            probes.update((added_a[0]+extra_b[0], extra_a[0]+added_b[0], extra_a[0]+extra_b[2]))
            a_mask, b_mask = base_a[-1], base_b[-1]
            assert a_mask ^ b_mask == size-1 and a_mask & b_mask == 0
            eb = set(extra_b)
            largest = 0
            for idx,target in enumerate(sorted(probes)):
                ab = sum((u := target-v) >= 0 and u & ~b_mask == 0 for v in extra_a)
                ba = sum((u := target-v) >= 0 and u & ~a_mask == 0 for v in extra_b)
                ee = sum(target-v in eb for v in extra_a)
                total = int(target < size) + ab + ba + ee
                assert ab <= 1 and ba <= 1 and ee <= 2 and total <= 3
                if idx % 40 == 0:
                    direct = sum((u := target-v) in eb or (u>=0 and u & ~b_mask == 0) for v in a)
                    assert direct == total
                largest = max(largest,total)
            print("guard two stages: N, #sampled sums, sampled peak, real ranks checked:",
                  size, len(probes), largest, len(added_a))
        m = size


def curve_extension():
    M, C = curve(7)
    T, E = curve(49)
    assert {(343*x)%M for x in C} == C and {(343*x)%T for x in E} == E
    folds = 0
    for u,v in ((0,0), (7,10), (M-1,T-2)):
        for sign in (-1,1):
            seed = [h for h in range(1,M) if (u-sign*h)%M in C and (v+sign*h)%T in E]
            for left, right in ((0,0),(5,9),(M-3,T-2)):
                sums = [(left+u-sign*h)%M+(right+v+sign*h)%T for h in seed]
                assert len(set(sums)) <= 3
                folds += 1
    P,Q = 64,4
    F = sorted(C | {x+M for x in C})
    t = 17
    aa = [Q*Q*(8*P+t+v)+Q*x for v in F for x in range(Q)]
    bb = [Q*Q*(8*P+t+v)+(Q+1)*x for v in F for x in range(Q)]
    counts = pairs(aa,bb)
    first = Q*Q*(2*(8*P+t)+M+1)
    end = Q*Q*(2*(8*P+t)+2*M)
    assert all(counts[y] for y in range(first, end))
    assert max(counts.values()) <= 844 and max(abs(x-y) for x,y in zip(aa,bb)) == Q-1
    print("curve product: complete interval length, peak, #fold tests:", end-first, max(counts.values()), folds)


def actual_sixty_percent():
    # p=512 の一段。全順位を正整数に移動し、球の実数半径は整数比較する。
    p, graph = quadratic_block(257)
    k = (p-1).bit_length()
    s = 0
    while True:
        next_L = 12+2*(s+1)+2*k
        if 4+s+1+next_L**0.5/16 > next_L/5:
            break
        s += 1
    L, Q = 12+2*s+2*k, 1 << s
    N, D = 1 << L, 16*Q**2*p**2
    best = 0
    witness = None
    for shift in (0, 1, p-1, p, p*p//3):
        hs = sorted((v+shift)%(p*p) for v in graph)
        a = [184*D+16*(Q**2*h+Q*x)+3 for h in hs for x in range(Q)]
        b = [184*D+16*(Q**2*h+(Q+1)*x)+1 for h in hs for x in range(Q)]
        assert all(N//2 <= u < N and abs(u-v) <= 2**(L/5-L**0.5/16) for u,v in zip(a,b))
        inside = sum(5*u.bit_count() <= 2*L for u in a)
        if inside > best:
            best, witness = inside, (shift, max(abs(u-v) for u,v in zip(a,b)))
    assert best >= N**0.5/2048
    print("60% actual: L,s,#added,#inside, guaranteed, (shift,maxgap):",
          L, s, len(a), best, N**0.5/2048, witness)


def beatty_and_shannon():
    from math import cos, pi, sin

    # (7b) と三角関数の試験。分布は端点に質量を置く場合を含む。
    for n in range(2, 9):
        size = 1 << n
        weights = [1+(x%5) if x<size//2 else int(x%3==0) for x in range(size)]
        total = sum(weights)
        diff = [sum(weights[x]*weights[(x-h)%size] for x in range(size)) for h in range(size)]
        tau = sum(weights[:size//2])/total-0.5
        width = max(1, int(tau*size/8))
        joined = set(range(size//2+width-1))
        test = [sum((x+v)%size in joined for v in range(width))/width for x in range(size)]
        assert all(v == 1 for v in test[:size//2])
        assert sum(t*w for t,w in zip(test,weights))/total-sum(test)/size >= 7*tau/8-1e-12
        signal = sum(w*cos(2*pi*h/size) for h,w in enumerate(diff))/total**2
        coef = sum(w*complex(cos(2*pi*x/size),sin(2*pi*x/size)) for x,w in enumerate(weights))/total
        assert abs(signal-abs(coef)**2) < 1e-10

    # 格子幅は有理数 769/3。禁じる差を分母を払って判定する。
    Q = 1024
    initial = [Q*h+v for h in range(32) for v in (0,1)]
    numerator, denominator = 769, 3
    chosen = []
    for v in initial:
        forbidden = False
        for u in chosen:
            d = (v-u)*denominator
            k = max(1, (d+numerator//2)//numerator)
            if abs(d-k*numerator)<denominator:
                forbidden = True
                break
        if not forbidden:
            chosen.append(v)
    grid = [k*numerator//denominator for k in range(ceil(32*Q*denominator/numerator))]
    other = []
    for h in range(32):
        count = sum(x//Q==h for x in chosen)
        other += [x for x in grid if x//Q==h][:count]
    assert len(chosen)==len(other) and max(pairs(chosen,other).values())==1
    assert all(abs(u-v)<Q for u,v in zip(chosen,other))
    print("Beatty finite: candidates, retained, peak; Shannon tests:",
          len(initial),len(chosen),1,7)


def finite_completion():
    a, b = [1,6,10], [2,8,11]
    p = 16
    perm = list(range(0,p,2)) + list(range(p-1,0,-2))
    small = [sum(((i>>j)&1)*4**j for j in range(3)) for i in range(8)]
    u = [p*p*x + p*i for x in small for i in range(p)]
    v = [2*p*p*x + p*i+perm[i] for x in small for i in range(p)]
    assert max(pairs(u,v).values()) == max(pairs(u,[-y for y in v]).values()) == 1
    overlap = set(pairs(a,v)) & set(pairs(u,b))
    assert len(overlap) <= len(a)*len(b)
    shift = 1 + max(overlap | {max(a)+max(b)})
    counts = pairs(a+[shift+x for x in u], b+[shift+y for y in v])
    first, end = 2*shift+2*p*p, 2*shift+64*p*p
    assert all(counts[x] for x in range(first,end))
    assert max(counts.values()) <= max(max(pairs(a,b).values()),2)
    print("finite completion: overlap targets, shift, covered length, peak:",
          len(overlap),shift,end-first,max(counts.values()))


def exact_guarded_counts(stages, shared_only=False):
    """全出力を桁ごとに読み、表現数と繰り上がりが同じ接頭語をまとめる。"""
    ga = [sum(((x >> j)&1)*4**j for j in range(4)) for x in range(16)]
    gb = [2*x for x in ga]
    types = range(1+len(stages))  # 0 は基礎集合。他は追加する唯一の段。
    choices = [(a,b) for a in types for b in types]
    # 一つの出力接頭語について、種類ごとに (繰り上がり 0, 1) の表現数を持つ。
    states = Counter({(1,0)*len(choices):1})
    size, most_states = 1, 1
    for j,(Q,prime) in enumerate(stages, 1):
        p, graph = quadratic_block(prime)
        hs = [(v+7+j)%(p*p) for v in graph]
        levels = [
            (16, [0,1,4,5], [0,2,8,10], [2], [0]),
            (Q*Q, [Q*i for i in range(Q)], list(range(Q)),
             [Q*i for i in range(Q)], [(Q+1)*i for i in range(Q)]),
            (p*p, [p*i for i in range(p)], list(range(p)), hs, hs),
            (256, ga, gb, [184], [184])
        ]
        if shared_only:
            levels = levels[2:]
        for radix, base_a, base_b, special_a, special_b in levels:
            # 各種類の和の分布を直に数える。終了済みの追加点の上位桁は 0。
            lhs = [base_a if a==0 or (a>j and not shared_only) else special_a if a==j else [0] for a in types]
            rhs = [base_b if b==0 or (b>j and not shared_only) else special_b if b==j else [0] for b in types]
            raw = [pairs(lhs[a],rhs[b]) for a,b in choices]
            transitions = Counter()
            for digit in range(radix):
                mat = tuple((w[digit],w[digit-1],w[digit+radix],w[digit+radix-1]) for w in raw)
                transitions[mat] += 1
            after = Counter()
            for state,prefixes in states.items():
                for mat,residues in transitions.items():
                    out = []
                    for i,(no0,no1,up0,up1) in enumerate(mat):
                        n0,n1 = state[2*i:2*i+2]
                        out.extend((n0*no0+n1*no1,n0*up0+n1*up1))
                    after[tuple(out)] += prefixes*residues
            states = after
            size *= radix
            assert sum(states.values()) == size
            most_states = max(most_states,len(states))
    histogram = Counter()
    for state,prefixes in states.items():
        lower,upper = sum(state[::2]),sum(state[1::2])
        assert lower >= 1
        histogram[lower] += prefixes
        histogram[upper] += prefixes
    assert sum(histogram.values()) == 2*size and max(histogram) == 3
    print("exact carry DP: form,#stages,N,peak,#sums with 3,largest #states:",
          "shared" if shared_only else "biased",len(stages),size,max(histogram),histogram[3],most_states)
    return histogram


if __name__ == "__main__":
    start = process_time()
    if argv[1:] == ["extension"]:
        quartic_checks()
        guarded_scales()
        curve_extension()
        actual_sixty_percent()
        beatty_and_shannon()
        finite_completion()
        exact_guarded_counts(((2,7),(1,3)))
        exact_guarded_counts(((2,7),(1,3),(2,7)))
        exact_guarded_counts(((1,7),(1,3),(1,7)), shared_only=True)
    else:
        rounded_and_crt()
        window()
        old_endpoint()
        entropy_peaks()
        neighbours()
        lookahead()
    print("one process, CPU seconds:", round(process_time() - start, 3))
