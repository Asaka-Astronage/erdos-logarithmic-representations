from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "shared-splits"))
import bases as et
import json
ek = et
def S(n):
    return {i for i in range(n.bit_length()) if n>>i&1}
def window(x, y):      # 表示 n=x+y で、加数の 1 の桁から、その桁以上にある n の最も近い 1 までの距離の最大（LOC(w) が成り立つ最小の w）
    n = x + y; sn = sorted(S(n)); w = 0
    for i in S(x) | S(y):
        w = max(w, min(k - i for k in sn if k >= i))
    return w

def reps(A, n):
    s = set(A); return [(x, n - x) for x in A if x <= n - x and (n - x) in s]

def per_n(A, N):
    out = {}
    for n in range(1, N + 1):
        R = reps(A, n)
        out[n] = (min(ek.carry_len(x, y) for x, y in R), min(window(x, y) for x, y in R), min(bin(x | y).count("1") - bin(n).count("1") for x, y in R), len(R))
    return out

def first_exceed(d, idx, t):
    L = [n for n in sorted(d) if d[n][idx] > t]; return L[0] if L else None
for row in json.loads(Path(__file__).with_name("witnesses.json").read_text()):
    p=per_n(row["A"],row["L"])
    longest=max(v[0] for v in p.values())
    first=[first_exceed(p,1,t) for t in (1,2,3)]
    print(row["K"],row.get("p","all"),row["s"],row["L"],"largest minimum carry",longest,
          "targets",[n for n in p if p[n][0]==longest],"first window failures",first)
assert all(window(x,y)<=et.carry_len(x,y) for x in range(512) for y in range(512) if x+y)
for a in ([0,1,2,3,5,8,12,18,22,26],[0,1,2,4,5,11,12,17,19,25]):
    p=per_n(a,31)
    assert max(v[0] for v in p.values())==2 and et.rmax(a)<=4
    print("K4 s2 optimum",a,[n for n in p if p[n][0]==2])
