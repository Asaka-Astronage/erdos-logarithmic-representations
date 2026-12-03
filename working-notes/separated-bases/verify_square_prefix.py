"""Verify the four square-shell path from its saved lists and the R2 finite certificate."""
import hashlib
import json
from array import array
from bisect import bisect_left, bisect_right
from collections import Counter
from math import ceil, isqrt, log
from pathlib import Path
from sys import byteorder


ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.parent / "20261130-0256_et_exc_r2/finite_extension"
q, s, N = 25, 65541, 1 << 32
digits = (0, 1, 3, 5, 6, 8, 14, 18)
extra = {904,913,894,2809,834,2124,1738,2140,94,2130,949,9,80,1719,2531,15,376,7696,4,76,7,212}
data = (SOURCE/"final.txt").read_bytes()
cutoff, count, *base = map(int, data.split())
prior = json.loads((SOURCE/"final_check.json").read_text())
assert base == sorted(set(base)) and len(base) == count == prior["size"]
assert prior["full_prefix"] == cutoff and prior["all_peak"] == 38
assert (N-1-2*s)//q <= cutoff
assert set(range(q)) <= {a+b for a in digits for b in digits}
assert s*s > N and max(extra) < s
rows = (ROOT/"square_prefix_trim.txt").read_text().splitlines()
remove = set(map(int, rows[0].split()[1:]))

def shifted_copy(offset, end):
    return {q*a+d+offset for a in base[:bisect_right(base,(end-1-offset)//q)]
            for d in digits if q*a+d+offset < end}

early = shifted_copy(0,2*s)
late = shifted_copy(s,N)
assert remove <= early and not (remove & (late|extra))
points = sorted(((early|late|extra) - remove) - {0,1})
local = int(rows[1].split()[1])-2
assert len(points) == local
j = m = 0
for i, a in enumerate(points):
    while j < len(points) and points[j] <= a+isqrt(a):
        j += 1
    m = max(m, j-i)
assert m <= 56

# Independent convolution of the initial segment, followed by explicit subtraction
# of every representation with a small endpoint. No floating-point FFT is used.
end = 5*s
small = points[:bisect_left(points,end)]
mask = bytearray(2*end)
for a in small:
    mask[2*a] = 1
assert len(small) < 65536
poly = int.from_bytes(mask, "little")
ordered = array("H")
ordered.frombytes((poly*poly).to_bytes(4*end,"little")[:2*end])
if byteorder != "little":
    ordered.byteswap()
balanced = array("H", ((z+1)//2 for z in ordered))
for a in small:
    if a*a >= end:
        break
    start = max(a,a*a-a)
    for b in small[bisect_left(small,start):bisect_left(small,end-a)]:
        balanced[a+b] -= 1
cuts = [4,16,256,65536,2*s,end]
peaks = []
missing = []
for lo, hi in zip(cuts,cuts[1:]):
    peaks.append(max(balanced[lo:hi]))
    missing += [n for n in range(lo,hi) if not balanced[n]]
assert peaks == [3,12,58,139,142] and missing == [4,5]
r = Counter((x+y)%q for x in digits for y in digits)
tail = [38*(r[(v-s)%q]+r[(v-2*s)%q])+
        2*sum((v-s-a)%q in digits for a in extra) for v in range(q)]
assert max(tail) == 284
starts = [4,16,256,65536]
t = [1+ceil(76*(1+log(lo))**.25) for lo in starts]
assert all(peak < cap for peak, cap in zip(peaks[:3]+[max(peaks[3:]+[(max(tail)+1)//2])],t))
print("R2 certificate sha256", hashlib.sha256(data).hexdigest(), "size", count,
      "full ordinary prefix", cutoff, "ordered peak", prior["all_peak"])
print("physical points by shell", [bisect_left(points,b)-bisect_left(points,a)
      for a,b in zip([2]+starts,starts+[N])], "window", m)
print("small exact balanced peaks", peaks, "thresholds", t, "small balanced holes", missing)
print("ordered tail bound by residue", tail)
print("q,phase,added,removed", q,s,len(extra),len(remove), "exact unavoidable cost",
      "4^(-7/8)+5^(-7/8)", sum(a**(-7/8) for a in missing))
