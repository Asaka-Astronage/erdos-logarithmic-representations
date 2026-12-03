# Test for approach 1 (key lemma proxy): for targets n_S = sum_{i in S} 2^i (|S| = m), write each representation
# n_S = a + b as a = e + sum_{i in X} 2^i (X subset of S).  How often is the same offset e (with the same pattern
# position set pi) reused by many different S?  Heavy reuse with free coordinates = "disentangled" structure, which
# Proposition B turns into large r.  Data: greedy basis (toy; r is not bounded).
import json, itertools
from collections import Counter, defaultdict
N, A = json.loads(open("greedy_32768.json").read())
SA = set(A)
L = 15
for m in (3, 4, 5):
    fam = defaultdict(set)      # (pi, e) -> set of S
    nt = 0; nrep = 0
    for S in itertools.combinations(range(L), m):
        n = sum(1 << i for i in S)
        if n > N: continue
        nt += 1
        for a in A:
            if a > n: break
            if (n - a) in SA:
                nrep += 1
                for mask in range(1 << m):
                    sub = sum(1 << S[i] for i in range(m) if mask >> i & 1)
                    fam[(mask, a - sub)].add(S)
    sizes = sorted(((len(v), k) for k, v in fam.items()), reverse=True)
    triv = [(s, k) for s, k in sizes if k[1] == 0]
    non = [(s, k) for s, k in sizes if k[1] != 0]
    print(f"m={m}: targets {nt}, reps {nrep}; largest families with offset e=0 (carry-free type): {[(s, bin(k[0])) for s, k in triv[:4]]}")
    print(f"      largest families with e!=0: {[(s, bin(k[0]), k[1]) for s, k in non[:6]]}")
    # how many coordinates stay free inside the largest e!=0 family: number of distinct S sharing (pi, e)
    hist = Counter(s for s, k in non)
    print(f"      histogram of family sizes (e!=0): {sorted(hist.items())[:8]} ... max {non[0][0] if non else 0}")
