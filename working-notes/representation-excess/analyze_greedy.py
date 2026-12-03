"""Independently replay and validate greedy witnesses and measure stopped prefixes."""
import csv
from math import sqrt
from pathlib import Path
import numpy as np
from run_greedy import configurations, label, LIMIT, DATA

MARKS = [100, 200, 500, 1000, 2000, 5000, 10_000, 20_000, 50_000,
         100_000, 200_000, 500_000, LIMIT]

def table(path, rows):
    with Path(path).open("w") as output:
        writer = csv.DictWriter(output, fieldnames=rows[0], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)

def audit(config):
    name = label(config)
    seq = np.loadtxt(DATA/(name+".tsv"), dtype=np.int32, skiprows=1, ndmin=2)
    r = np.zeros(2*LIMIT+1, dtype=np.int32)
    gaps, items = seq.T
    assert tuple(seq[0]) == (0,0) and np.all(np.diff(gaps)>0)
    assert len(np.unique(items)) == len(items)
    assert np.all((items>=0) & (items<=gaps)) and gaps[-1] <= LIMIT
    old = set()
    last = -1
    i = 0
    rows = []
    for n in MARKS:
        while i < len(items) and gaps[i] <= n:
            gap, a = map(int,seq[i])
            assert not r[gap] and np.all(r[last+1:gap] > 0)
            if i:
                assert gap-a in old or (config[0] in ('cap_all','reserve') and gap==2*a)
            r[a+items[:i]] += 1
            r[2*a] += 1
            old.add(a)
            last = gap
            i += 1
        assert np.all(r[:n+1]>0)
        pairs = i*(i+1)//2
        inside = int(r[:n+1].sum())
        spill = int(r[n+1:2*n+1].sum())
        excess = inside-(n+1)
        assert pairs == inside+spill and excess >= 0
        right = r[n//2+1:n+1]
        rows.append(dict(method=name,N=n,m=i,W0=i/sqrt(2*n),W_pos=(i-1)/sqrt(2*n),
                         max_N=int(r[:n+1].max()),max_2N=int(r[:2*n+1].max()),
                         excess=excess,spill=spill,duplicate_share=excess/inside,
                         window_duplicate_share=1-len(right)/int(right.sum()),
                         repeated_targets=int(np.sum(r[:n+1]>=2)),mean=inside/(n+1)))
    # Check the final histogram independently, via ordered convolution using an FFT.
    size = 1 << (2*LIMIT).bit_length()
    indicator = np.zeros(size)
    indicator[items] = 1
    conv = np.fft.irfft(np.fft.rfft(indicator)**2,n=size)[:2*LIMIT+1]
    expected = 2*r
    expected[2*items] -= 1
    assert np.max(np.abs(conv-expected)) < 1.e-6
    sorted_items=np.sort(items)
    for row in rows:
        n=row["N"]
        m=int(np.searchsorted(sorted_items,n,side="right"))
        row.update(final_m_at_N=m,final_W_pos=(m-1)/sqrt(2*n),
                   final_max_N=int(r[:n+1].max()),final_max_2N=int(r[:2*n+1].max()))
    return rows

if __name__ == "__main__":
    rows = []
    for cfg in configurations():
        rows.extend(audit(cfg))
    table("greedy.tsv", rows)
    finals = [r for r in rows if r["N"]==LIMIT]
    for r in sorted(finals,key=lambda x:(x["max_N"],x["m"])):
        print(r["method"],r["m"],round(r["W_pos"],5),r["max_N"],r["max_2N"])
