"""Exact integer-window counts; standalone except for optional fixture refresh."""
import os
for name in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","VECLIB_MAXIMUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[name] = "1"
import argparse
import csv
import json
import math
from pathlib import Path
import re
import subprocess

import numpy as np

ROOT = Path(__file__).resolve().parent
LOG = ROOT.parent / "20261129-0543_et_logbarrier"
GAP = ROOT.parent / "20261129-0543_et_bounded_gap" / "evidence"
ROWS, MODELS, STAGES, SCANS, PERIOD = [], [], [], [], []


def refresh():
    fixtures = {}
    for cap in (4, 5, 6, 7):
        filename = "frontier.txt" if cap < 6 else f"frontier{cap}_long.txt"
        line = next(x for x in (LOG / "results" / filename).read_text().splitlines()
                    if x.startswith(f"cap={cap} "))
        endpoint, points = re.search(r"longest=(\d+) points=([\d,]+)", line).groups()
        fixtures[f"prefix{cap}"] = {"A": list(map(int,points.split(","))),
                                    "end": int(endpoint), "cap": cap, "source": filename}
    for path in sorted(GAP.glob("witness_*.json")):
        rec = json.loads(path.read_text())
        fixtures[path.stem] = {"A": rec["A"], "B": rec["B"], "cap": rec["K"],
                               "end": rec["best"], "source": path.name}
    for seed in (17, 73, 203):
        args = [str(LOG / "anneal"), "prefix", "96", str(seed), "50000", "8"]
        rec = json.loads(subprocess.check_output(args, cwd=ROOT))
        fixtures[f"anneal{seed}"] = {"A": rec["points"], "end": 192,
                                     "cap": rec["objective"], "source": args[1:]}
    (ROOT / "fixtures.json").write_text(json.dumps(fixtures, indent=1)+"\n")


def reps(a, b=None):
    a = np.array(a, dtype=np.int64)
    b = a if b is None else np.array(b, dtype=np.int64)
    end = int(a.max()+b.max())+1
    size = 1 << (end-1).bit_length()
    def spectrum(values):
        buf = np.zeros(size)
        buf[values] = 1
        return np.fft.rfft(buf)
    fa = spectrum(a)
    fb = fa if b is a else spectrum(b)
    raw = np.fft.irfft(fa*fb, size)[:end]
    r = np.rint(raw).astype(np.int64)
    assert np.max(np.abs(raw-r)) < 1e-4 and r.min() >= 0
    assert int(r.sum()) == len(a)*len(b)
    return r


def lengths(n):
    return sorted({n, *(1<<k for k in range(n.bit_length()))})


def measure(name, r, n, *, seed="", period=0, slope=None):
    if period:
        r = np.resize(r[:period], 3*n)
    assert len(r) >= 3*n
    prefix = np.empty(len(r)+1, np.int64)
    prefix[0] = 0
    np.cumsum(r, out=prefix[1:])
    core = r[n:3*n]
    MODELS.append(dict(model=name, seed=seed, N=n, lo=int(core.min()),
                       hi=int(core.max()), holes=int((core==0).sum()),
                       mean_r2=float(np.mean(core.astype(float)**2))))
    # A fixed finite set, several observation scales at the same L.
    if name in {"prefix6","prefix7","witness_4_1","witness_6_2","digits","rankstage","tang"}:
        for L in (1,4,16,64,256,1024):
            candidates = []
            for m0 in lengths(n):
                if m0<4*L or np.min(r[m0:2*m0+L])<1:
                    continue
                values = prefix[m0+L:2*m0+L+1]-prefix[m0:2*m0+1]
                var = float(values.var())
                candidates.append((m0,var/L,var/float(values.mean())))
            if candidates:
                peak = max(candidates,key=lambda v:v[1])
                SCANS.append(dict(model=name,L=L,scales=len(candidates),
                                  N_min=candidates[0][0],N_max=candidates[-1][0],
                                  min_V_per_L=min(v[1] for v in candidates),
                                  max_V_per_L=peak[1],argmax_N=peak[0],
                                  max_F=max(v[2] for v in candidates)))
    for L in lengths(n):
        s = prefix[n+L:2*n+L+1] - prefix[n:2*n+1]
        mu, var = float(s.mean()), float(s.var())
        f = var / mu if mu else math.nan
        row = dict(model=name, seed=seed, N=n, L=L, starts=n+1,
                   mu=mu, V=var, F=f, V_per_L=var/L, log2L=math.log2(L),
                   log2F=math.log2(f) if f>0 else ("-inf" if f==0 else "nan"),
                   detrended_F="")
        if slope is not None:
            row["detrended_F"] = float(np.var(s-slope*L*np.arange(n+1)))/mu
        ROWS.append(row)


def random_models():
    n = 65536
    x = np.arange(1, 3*n+1, dtype=float)
    for label, c, logarithmic in (("random2",2,False),("random3",3,False),
                                   ("random4",4,False),("erdoslog",2,True)):
        prob = c/(2*np.sqrt(x))
        if logarithmic:
            prob *= np.sqrt(np.log1p(x))
        for seed in range(16):
            # Common uniforms allow a nested comparison of the density choices.
            gen = np.random.default_rng(2601129+seed)
            a = np.flatnonzero(gen.random(len(x)) < np.minimum(1,prob))+1
            r = reps(a)
            measure(label, np.pad(r, (0,max(0,3*n-len(r)))), n, seed=seed)


def cyclic(p):
    m = p*p
    x = np.arange(p, dtype=np.int64)
    a = np.unique(np.concatenate([x+p*((2*k*x*x+t)%p)
                                  for k in (3,4,6) for t in (-1,0,1)]))
    r = reps(a)
    folded = np.zeros(m,np.int64)
    folded[:min(m,len(r))] = r[:m]
    folded[:max(0,len(r)-m)] += r[m:]
    assert 1 <= folded.min() <= folded.max() <= 324
    assert folded.sum() == len(a)**2
    n = m//4
    measure(f"cyc{p}", folded, n, period=m)
    measure(f"lift{p}", r, n, slope=(len(a)/m)**2)
    all_prefix = np.r_[0,np.cumsum(np.r_[folded,folded[:n]])]
    for L in lengths(n):
        all_s = all_prefix[L:L+m]-all_prefix[:m]
        mu = float(all_s.mean())
        assert abs(mu-L*len(a)**2/m)<1e-7
        # Exactly L of the m full-period starts see residue zero.
        residual = all_s.copy()
        residual[0] -= 9*p
        if L>1:
            residual[m-L+1:] -= 9*p
        PERIOD.append(dict(p=p,m=m,L=L,full_F=float(all_s.var())/mu,
                           single_spike_prediction=1-L/m,
                           residual_V_per_L=float(residual.var())/L))
    extra = dict(p=p, m=m, size=len(a), cyclic_min=int(folded.min()),
                 cyclic_max=int(folded.max()), all_residues=m)
    for rec in MODELS[-2:]:
        rec.update(extra)


def fixture_models():
    for name, rec in json.loads((ROOT/"fixtures.json").read_text()).items():
        r = reps(rec["A"], rec.get("B"))
        first_hole = np.flatnonzero(r==0)
        covered = int(first_hole[0])-1 if len(first_hole) else len(r)-1
        assert covered >= rec["end"] and max(r) <= rec["cap"]
        n = rec["end"]//3
        measure(name, r, n)
        MODELS[-1].update(size=len(rec["A"]), second_size=len(rec.get("B",rec["A"])),
                          prefix_end=covered, peak_all=int(r.max()))


def digit_and_stage():
    a = np.array([0])
    for j in range(9):
        a = np.concatenate([a, a+4**j])
    r = reps(a,2*a)
    assert np.all(r==1)
    measure("digits",r,65536)
    P,Q,M,G,Z = 16,9,5,48,32
    u = P*Q
    X = M*u
    ci = [pow(u,-1,M)*v%M for v in (0,1,2)]
    a, b = [], []
    for y in range(P):
        x = Q*y//P
        side_index = y - (P*x+Q-1)//Q
        tau = (-pow(u,-1,M)*G*((X+P//2+P*x)//G))%M
        for c in ci:
            for z in range(Z+1):
                offset = u*(c+tau+M*z)
                a.append(X+P//2+P*x+side_index*(P//4)+offset)
                b.append(X+Q//3+Q*y+offset)
    a,b = np.sort(a),np.sort(b)
    assert max(abs(a-b))==6 and len(set(b-a))==12
    r = reps(a,b)
    assert (r[16*X:20*X+1].min(),r[16*X:20*X+1].max())==(13,106)
    # This N tests the full exact stage. Include a second fixed-origin diagnostic
    # below only if explicitly marked: the primary table always uses [N,2N].
    measure("rankstage",r,8*X)
    measure("rankstage16X",r,16*X)


def tang_blocks():
    a = np.array([],dtype=np.int64)
    energy = 0
    intervals = []
    for p in (149,173,197,229):
        x = np.arange(p,dtype=np.int64)
        q = p*p
        base = np.unique(np.concatenate([x+2*p*((k*x*x)%p) for k in (3,4,6)]))
        v = np.unique(np.concatenate([base+i for i in (0,2*q-p,2*q,2*q+p)]))
        t = 3*q//4
        vrep = reps(v)
        assert vrep[4*q:6*q].min()>=1 and vrep.max()<=256
        left, right = 4*q+2*t, 6*q+2*t
        if intervals:
            assert left<=intervals[-1][1]
        intervals.append((left,right))
        prior = len(a)
        a = np.union1d(a,v+t)
        r = reps(a)
        new_energy = int(np.dot(r,r))
        # Exact multiplied inequality in Tang's Lemma 6, including its strict sign.
        upper = 24*prior**3 + p*(928*prior**2+6672*p*prior+73728*q)
        assert p*(new_energy-energy) < upper
        assert min(r[left:right])>=1
        STAGES.append(dict(p=p,shift=t,old_size=prior,union_size=len(a),
                           left=left,right_exclusive=right,energy=new_energy,
                           energy_increment=new_energy-energy,lemma6_numerator=upper))
        energy = new_energy
    n=intervals[0][0]
    assert 3*n<=intervals[-1][1] and np.all(r[n:3*n]>=1)
    measure("tang",r,n)


def quiet_stage(M, q, name, verify=False):
    # First stage with old set {0} and B=1. Enumerate only r(j)-2 on [N,3N).
    from collections import Counter
    J, n, B = 4*M, M*q, 1
    high = [j*q-j*j for j in range(2,J+1)]
    exc = Counter()
    for h, following in zip(high,high[1:]):
        for v in range(max(n,following+B), min(3*n,h+B+q)):
            exc[v] += 2
    for i,h in enumerate(high):
        if n <= h < 3*n:
            exc[h] += 2
        for j in range(i,len(high)):
            v = h+high[j]
            if n <= v < 3*n:
                exc[v] += 1 if i==j else 2
    assert max(exc.values()) <= 6
    if verify:
        a = sorted({0,*range(B,B+q),*high})
        dense = reps(a)
        assert np.array_equal(dense[n:3*n], [2+exc[j] for j in range(n,3*n)])
        direct_prefix = np.r_[0,np.cumsum(dense[n:3*n])]
    MODELS.append(dict(model=name, seed="", N=n, lo=2, hi=2+max(exc.values()),
                       holes=0, mean_r2=4+sum(4*v+v*v for v in exc.values())/(2*n)))
    for L in lengths(n):
        changes = Counter({n:0,2*n+1:0})
        for v,x in exc.items():
            left, right = max(n,v-L+1), min(2*n,v)
            if left<=right:
                changes[left]+=x
                changes[right+1]-=x
        prev = n
        excess = total = squared = 0
        for pos,delta in sorted(changes.items()):
            total += (pos-prev)*excess
            squared += (pos-prev)*excess**2
            prev,excess=pos,excess+delta
        count = n+1
        mu = 2*L+total/count
        var = (count*squared-total**2)/count**2
        f = var/mu
        if verify:
            sums = direct_prefix[L:L+count]-direct_prefix[:count]
            assert math.isclose(float(sums.var()),var,rel_tol=1e-11,abs_tol=1e-12)
        ROWS.append(dict(model=name, seed="", N=n, L=L, starts=count, mu=mu, V=var,
                         F=f, V_per_L=var/L, log2L=math.log2(L),
                         log2F=math.log2(f) if f else "-inf", detrended_F=""))


def write_table(path, rows):
    cols = list(dict.fromkeys(k for row in rows for k in row))
    with (ROOT/path).open("w",newline="") as handle:
        writer = csv.DictWriter(handle,cols,delimiter="\t",lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def audit():
    # Independent direct pair enumeration and direct sliding windows at small p.
    p=13
    a = {x+p*((2*k*x*x+t)%p) for x in range(p) for k in (3,4,6) for t in (-1,0,1)}
    direct = [0]*(2*max(a)+1)
    for x in a:
        for y in a:
            direct[x+y]+=1
    assert np.array_equal(reps(sorted(a)), direct)
    n=p*p//4
    for row in (r for r in ROWS if r["model"] in ("cyc13","lift13")):
        L=row["L"]
        def at(j):
            return direct[j] + (direct[j+p*p] if row["model"]=="cyc13" and j+p*p<len(direct) else 0)
        sums=[sum(at(j) for j in range(i,i+L)) for i in range(n,2*n+1)]
        tot=sum(sums)
        var=((n+1)*sum(v*v for v in sums)-tot**2)/(n+1)**2
        assert abs(row["V"]-var)<1e-8 and abs(row["mu"]-tot/(n+1))<1e-9

    for p in (13,53):
        m=p*p
        x=np.arange(p)
        points=np.unique(np.concatenate([x+p*((2*k*x*x+t)%p)
                                         for k in (3,4,6) for t in (-1,0,1)]))
        indicator=np.zeros(m)
        indicator[points]=1
        rhat=np.fft.fft(indicator)**2
        for row in (row for row in PERIOD if row["p"]==p):
            window=np.zeros(m)
            window[:row["L"]]=1
            weights=abs(np.fft.fft(window)[1:])**2
            spectral_var=np.sum(abs(rhat[1:])**2*weights)/m**2
            mu=row["L"]*len(points)**2/m
            assert math.isclose(spectral_var/mu,row["full_F"],rel_tol=1e-12)
            residual_var=np.sum(abs(rhat[1:]-9*p)**2*weights)/m**2
            assert math.isclose(residual_var/row["L"],row["residual_V_per_L"],rel_tol=1e-12)

    # Check the quiet-stage induction with nontrivial pre-existing points.
    old={0,1,2,4,5}
    B,M,q=11,16,32768
    high={j*q-j*j for j in range(2,4*M+1)}
    stage=sorted(old.union(range(B,B+q),high))
    r=reps(stage)
    T=B+max(high)+q-1
    assert r[:T+1].min()>=1
    n=M*q
    local=r[n:3*n]
    assert 2<=local.min()<=local.max()<=8
    residues=(np.flatnonzero(local>2)+n)%q
    assert np.all((residues<=B)|(residues>=q-2*(4*M)**2))


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--refresh-fixtures",action="store_true")
    args=parser.parse_args()
    if args.refresh_fixtures:
        refresh()
    fixture_models()
    random_models()
    for p in (13,29,53,101,197,397,797,1597):
        assert all(p%i for i in range(2,math.isqrt(p)+1)) and p%8==5
        cyclic(p)
    digit_and_stage()
    tang_blocks()
    for k in (16,20,24,35):
        quiet_stage(32,1<<k,f"quiet{k}",verify=(k==16))
    audit()
    write_table("curves.tsv",ROWS)
    write_table("models.tsv",MODELS)
    write_table("tang_stages.tsv",STAGES)
    write_table("scale_checks.tsv",SCANS)
    write_table("cyclic_control.tsv",PERIOD)
    print(f"{len(ROWS)} windows, {len(MODELS)} specimens, {len(STAGES)} Tang blocks; checks passed.")
