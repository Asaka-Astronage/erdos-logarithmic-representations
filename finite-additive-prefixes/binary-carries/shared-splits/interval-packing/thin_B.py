"""問3：先の共有切断の証明 §3 の薄い基底 B（式 (5)）の有限切り出し。Q=2^j の標的 Q+t の全表示を殻の対ごとに CRT で列挙し、
U_t を区間の和として持ち、座標圧縮して τ・ν・τ*・Δ を厳密に出す。整数のみ。"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sys
import cuts
from math import gcd

def shell(i):
    s = 1 << (i // 2); p = (2, 3, 5, 7)[i % 4]; m = 1
    while m * p <= s // 16: m *= p
    return (1 << i) + s, (1 << (i + 1)) - s, m
def inB(x):
    if x < (1 << 20): return False
    i = x.bit_length() - 1
    lo, hi, m = shell(i)
    return lo <= x <= hi and x % m == 0
def reps(n):
    """n = x + y, x,y∈B の全ての順序つき表示の x の一覧"""
    out = []
    top = n.bit_length()
    for i in range(20, top):
        lo, hi, m = shell(i)
        hi = min(hi, n)
        for h in range(20, top):
            lo2, hi2, m2 = shell(h)
            a, b = max(lo, n - hi2), min(hi, n - lo2)
            if a > b: continue
            # x ≡ 0 (m), x ≡ n (m2)
            g = gcd(m, m2)
            if n % g: continue
            l = m // g * m2
            # x = m*k, m*k ≡ n (mod m2) → (m/g) k ≡ n/g (mod m2/g)
            mm = m2 // g
            k0 = (n // g) * pow(m // g, -1, mm) % mm if mm > 1 else 0
            x0 = m * k0
            x = x0 + ((a - x0 + l - 1) // l) * l
            while x <= b:
                out.append(x); x += l
    for x in out: assert inB(x) and inB(n - x)
    return sorted(set(out))

def measures(j, E):
    Q = 1 << j
    ivs = []; nrep = []
    for t in E:
        xs = reps(Q + t); nrep.append(len(xs))
        ivs.append([(max(0, x - t), min(x, Q)) for x in xs])
    if any(not v for v in ivs): return None
    # 掃引：端点で並べ、各標的の被覆数を持ちながら「その点を含む標的の集合」の型を集める
    ev = []
    for i, v in enumerate(ivs):
        for lo, hi in v: ev.append((lo, 0, i)); ev.append((hi + 1, 1, i))
    ev.sort(key=lambda e: e[0])
    cnt = [0] * len(E); cur = 0; pat = set(); k = 0; n = len(ev)
    while k < n:
        p = ev[k][0]
        while k < n and ev[k][0] == p:
            _, typ, i = ev[k]; k += 1
            if typ == 0:
                cnt[i] += 1
                if cnt[i] == 1: cur |= 1 << i
            else:
                cnt[i] -= 1
                if cnt[i] == 0: cur &= ~(1 << i)
        if cur: pat.add(cur)
    keys = list(pat)
    small = [sum(1 << q for q, p in enumerate(keys) if (p >> i) & 1) for i in range(len(E))]
    tau, hs = cuts.tau_exact(small, len(keys))
    nu, mt = cuts.nu_exact(small)
    ts = cuts.tau_star(small, len(keys))
    return dict(j=j, nE=len(E), tau=tau, nu=nu, taustar=ts, delta=cuts.delta(small, len(keys)), reps=(min(nrep), max(nrep)), comp=max(len(v) for v in ivs))

if __name__ == "__main__":
    print("j | 標的 | |E| | τ | ν | τ* | Δ | 順序つき表示数(最小,最大)")
    for j in (44, 48, 64, 96, 128):
        e_max = j // 4 - 10
        Ej = [1 << e for e in range(0, e_max + 1)]
        m = measures(j, Ej); print(j, "| E_j（先の証明 の 2 冪、t ≤ 2^{⌊j/4⌋-10}）|", m["nE"], "|", m["tau"], "|", m["nu"], "|", m["taustar"], "|", m["delta"], "|", m["reps"], flush=True)
        M = 1 << e_max
        if M <= 64:
            Ei = list(range(1, M + 1))
            m = measures(j, Ei); print(j, f"| E_int(M), M=2^{{⌊j/4⌋-10}}={M} |", m["nE"], "|", m["tau"], "|", m["nu"], "|", m["taustar"], "|", m["delta"], "|", m["reps"], flush=True)
    for j in (44, 48):
        Eall = [1 << e for e in range(0, j - 1)]
        m = measures(j, Eall)
        print(j, "| E_pow 全部（t=2^e ≤ Q/4）|", m and (m["nE"], m["tau"], m["nu"], m["taustar"], m["delta"], m["reps"]), flush=True)
