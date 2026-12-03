"""Recount unordered sums on the index lattice and draw the same levels in three charts."""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"
import csv
import json
import math
import sys
from collections import defaultdict
from functools import cache
from pathlib import Path
import xml.etree.ElementTree as ET

import numpy as np

ROOT = Path(__file__).resolve().parent
HYP = ROOT.parent / '20261130-0400_et_hyperbola'
HAND = ROOT.parents[1] / 'RESULTS/et_hand_grid/data.json'
TABLE = ROOT / 'tables'
FIG = ROOT / 'figures'
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT.parent / '20261129-1344_q_et_single_r4'))
from stages import curve, make_basis


def csv_out(name, rows):
    with (TABLE / (name + '.csv')).open('w', newline='') as stream:
        writer = csv.DictWriter(stream, list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def exact_orders(a, b, stop):
    # Kronecker substitution. Every coefficient is <= min(len(a),len(b)) < base.
    width = max(1, (min(len(a), len(b)).bit_length() + 7) // 8)
    def encode(vals):
        digits = bytearray(width * (stop + 1))
        for v in vals:
            if v <= stop:
                digits[width * int(v)] = 1
        return int.from_bytes(digits, 'little')
    x = encode(a)
    product = x * (x if a is b else encode(b))
    size = width * (stop + 1)
    data = (product % (1 << (8 * size))).to_bytes(size, 'little')
    return np.array([int.from_bytes(data[j:j + width], 'little') for j in range(0, size, width)])


def stage_points(p, d, stop):
    allowed = set(curve(p))
    @cache
    def update(x, y, carries, first):
        nxt = set()
        for e in carries:
            for s in ((0,) if first else (0, 1)):
                hi, u = divmod(x + s + e, p)
                for t in (0, 1):
                    carry, v = divmod(y + t + hi, p)
                    if (u, v) in allowed:
                        nxt.add(carry)
        return tuple(sorted(nxt))
    a = []
    for off in range(stop + 1):
        z = off
        states = (0,)
        for h in range(d):
            z, x = divmod(z, p)
            z, y = divmod(z, p)
            states = update(x, y, states, h == 0)
            if not states:
                break
        if states:
            a.append(off)
    return a


def enumerate_pairs(vals, lo, hi):
    a = np.asarray(vals, dtype=np.int64)
    assert np.all(np.diff(a) > 0) and min(a) >= 0
    i, j = np.triu_indices(len(a))
    sums = a[i] + a[j]
    keep = (sums >= lo) & (sums <= hi)
    n, i, j = sums[keep], i[keep], j[keep]
    r = np.bincount(n - lo, minlength=hi - lo + 1)
    check = exact_orders(a, a, hi)[lo:]
    diag = np.isin(np.arange(lo, hi+1), 2*a)
    assert np.array_equal(2*r - diag, check)
    # At each height the k values are distinct and at least 2 apart.
    k = j-i
    order = np.lexsort((k, n))
    assert np.all(np.diff(k[order])[np.diff(n[order]) == 0] >= 2)
    return a, n, i, j, r


def rank_curvature(a, n, i, j, lo, hi, h):
    valid = (i >= h) & (j + h < len(a)) & (i*i+j*j > 0)
    x, y = i[valid], j[valid]
    d1x, d1y = (a[x+h]-a[x-h])/(2*h), (a[y+h]-a[y-h])/(2*h)
    d2x, d2y = (a[x+h]+a[x-h]-2*a[x])/h**2, (a[y+h]+a[y-h]-2*a[y])/h**2
    curvature = np.hypot(x, y) * abs(d2x*d1y**2+d2y*d1x**2) / (d1x**2+d1y**2)**1.5
    # 12 decimals merge floating-point roundoff on the exact circle.
    curvature = curvature.round(12)
    bins = np.minimum(7, 8*(n[valid]-lo)//(hi-lo+1))
    ranks = np.empty(len(x))
    for b in range(8):
        mask = bins == b
        values = curvature[mask]
        if not len(values):
            continue
        ordered = np.sort(values)
        ranks[mask] = (np.searchsorted(ordered, values, 'left') +
                       np.searchsorted(ordered, values, 'right')) / (2*len(values))
    return valid, ranks, curvature


def sample(name, vals, lo, hi, threshold=None, figure=False, square=False, offset=False, details=None):
    a, n, i, j, r = enumerate_pairs(vals, lo, hi)
    if threshold is None:
        threshold = max(2, int(np.sort(r)[math.ceil(.99 * len(r))-1]))
    hot = r[n-lo] >= threshold
    k = j-i
    u = k / np.maximum(1, np.hypot(i, j))
    peak = int(r.max())
    peaks = np.flatnonzero(r == peak) + lo
    target = int(peaks[-1] if name.startswith('hand') or name == 'opt200' else peaks[0])
    countrow = dict(model=name, lo=lo, hi=hi, size=len(a), holes=int(sum(r == 0)), pairs=int(r.sum()),
                    threshold=threshold, high_levels=int(sum(r >= threshold)), peak=peak,
                    num_peaks=len(peaks), figure_level=target)
    geom, curv = [], []
    for label, selected in [('red', hot), ('other', ~hot)]:
        keep = selected & (i+j > 0)
        geom.append(dict(model=name, group=label, eligible=int(keep.sum()), sum_k=int(k[keep].sum()),
                         sum_u=float(u[keep].sum()), near=int(sum(u[keep] <= 1/3)),
                         far=int(sum(u[keep] >= 2/3))))
    for h in (1, 2):
        valid, ranks, curvature = rank_curvature(a, n, i, j, lo, hi, h)
        for label, keep in [('red', hot[valid]), ('other', ~hot[valid])]:
            curv.append(dict(model=name, h=h, group=label, eligible=int(keep.sum()),
                             sum_percentile=float(ranks[keep].sum()), zero=int(sum(curvature[keep] == 0))))
    if figure and details is not None:
        chosen = (n == target) | (hot if name in ('hand55','opt200') else False)
        for z, x, y in zip(n[chosen], i[chosen], j[chosen]):
            details['selected_pairs'].append(dict(model=name, height=int(z), r=int(r[z-lo]), i=int(x),
                        j=int(y), k=int(y-x), a_offset=int(a[x]), b_offset=int(a[y]), selected=int(z==target)))
        allhits = np.bincount(k,minlength=len(a))
        redhits = np.bincount(k[hot],minlength=len(a))
        details['rows'].extend(dict(model=name,k=t,heights=int(allhits[t]),red_heights=int(redhits[t]))
                               for t in range(len(a)))
        if name in ('hand55','opt200'):
            rowsets=[set(n[k==t]) for t in range(len(a))]
            details['row_overlap'].extend(dict(model=name,k=t,l=l,shared=len(rowsets[t]&rowsets[l]))
                                    for t in range(len(a)) for l in range(t+1,len(a)))
    if figure:
        plot(name, a, lo, hi, n, i, j, r, threshold, target, square, offset)
    return countrow, geom, curv


BLUE, RED, TEAL = '#184f77', '#b53a2a', '#1b7466'
def plot(name, a, lo, hi, n, i, j, r, threshold, target, square, offset):
    svg = ET.Element('svg', xmlns='http://www.w3.org/2000/svg', width='1260', height='465',
                     viewBox='0 0 1260 465', role='img')
    def node(tag, **attributes):
        return ET.SubElement(svg, tag, {k.replace('_', '-'): str(v) for k, v in attributes.items()})
    def txt(x, y, value, size=13, color='#293d4c', align='start', bold=False):
        el = node('text', x=x, y=y, fill=color, font_size=size, text_anchor=align,
                  font_weight='600' if bold else '400', font_family='Helvetica, Hiragino Sans, Noto Sans JP, sans-serif')
        el.text = value
    def line(x1,y1,x2,y2,color='#d7dfe0',w=1):
        node('line',x1=x1,y1=y1,x2=x2,y2=y2,stroke=color,stroke_width=w)
    def path(xs,ys,col,w):
        data = ' '.join(('M' if t == 0 else 'L')+f'{x:.2f},{y:.2f}' for t,(x,y) in enumerate(zip(xs,ys)))
        node('path',d=data,fill='none',stroke=col,stroke_width=w)
    titles = {'hand55':'有限最適集合　N = 55','opt200':'有限最適集合　N = 200',
              'squares':'平方数','random0':'ランダム基底　標本 0',
              'stage17':'定理 L の一段　p = 17'}
    node('title').text = titles[name] + ' | index lattice, shear and row incidence'
    node('desc').text = 'Each dark red point on the chosen contour is one unordered representation. The vertical stack at its height lists their distinct index differences.'
    node('rect',x=0,y=0,width=1260,height=465,fill='#fbfcfa')
    txt(28,35,titles[name],23,bold=True)
    variable = 'm' if offset else 'n'
    subtitle = ('m = n − 2·17³²。i, j はこの段の下端から数えた番号。' if offset else '番号は 0 始まり。対角を含め、各組を 1 回数える。')
    txt(28,60,subtitle,14)
    guide = sorted(set([int(round(.52*target)), int(round(.77*target))]))
    levels = guide + [target]
    maxrank = int(np.searchsorted(a, max(0,target-a[0]), 'right')-1)
    lim = max(2,maxrank+1)
    bottom,side = 385,260
    def axes(left,title,ylabel):
        txt(left,98,title,17,bold=True)
        for v in np.unique(np.round(np.linspace(0,lim,5)).astype(int)):
            x, y = left+v/lim*side, bottom-v/lim*side
            line(x,bottom,x,bottom-side); line(left,y,left+side,y)
            txt(x,bottom+18,str(v),12,align='middle'); txt(left-8,y+4,str(v),12,align='end')
        line(left,bottom,left+side,bottom,'#71828b')
        line(left,bottom,left,bottom-side,'#71828b')
        txt(left+side/2,bottom+37,'i',14,align='middle')
        txt(left-8,bottom-side-8,ylabel,13,align='end')
    ax0,ax1=56,385
    axes(ax0,'番号格子','j'); axes(ax1,'番号差の格子','k = j − i')
    if lim <= 32:
        for x in range(lim):
            for y in range(x,lim):
                for left,v in [(ax0,y),(ax1,y-x)]:
                    node('circle',cx=f'{left+x/lim*side:.2f}',cy=f'{bottom-v/lim*side:.2f}',r=1.1,fill='#a2aeb1')
    line(ax0,bottom,ax0+side,bottom-side,'#90a29f')
    idx=np.arange(len(a))
    for z in levels:
        if z < 2*a[0]:
            continue
        if square:
            xx=np.linspace(0, math.sqrt(z/2), 320)
            yy=np.sqrt(z-xx**2)
        else:
            # Exact knots of the contour of the two piecewise-linear interpolants.
            low=max(a[0],z-a[-1]); high=z/2
            knots=np.unique(np.r_[low,high,a[(a>=low)&(a<=high)],(z-a)[(z-a>=low)&(z-a<=high)]])
            xx=np.interp(knots,a,idx); yy=np.interp(z-knots,a,idx)
        clr = RED if z == target else '#8cacb4'
        for left,v in [(ax0,yy),(ax1,yy-xx)]:
            path(left+xx/lim*side,bottom-v/lim*side,clr,1.8 if z == target else 1.25)
    pi,pj=i[n==target],j[n==target]
    for left,v in [(ax0,pj),(ax1,pj-pi)]:
        for x,y in zip(pi,v):
            node('circle',cx=f'{left+x/lim*side:.2f}',cy=f'{bottom-y/lim*side:.2f}',
                 fill=RED,r=3.8 if len(pi)<20 else 2.15,stroke='#fff' if len(pi)<60 else 'none',stroke_width=.45)
    left,right=727,1222
    wl=max(lo,min(target-12,hi-24)); wh=min(hi,wl+24)
    spacing=(right-left)/(wh-wl+1)
    xx=lambda z:left+(z-wl+.5)*spacing
    txt(left,98,'各高さを通る行',17,bold=True)
    txt(right,98,'赤は r ≥ '+str(threshold),13,RED,'end')
    local=(wl<=n)&(n<=wh)
    maxk=max(2,int(np.max(j[local]-i[local])))
    for v in np.unique(np.round(np.linspace(0,maxk,5)).astype(int)):
        y=bottom-177*v/maxk
        line(left,y,right,y);txt(left-8,y+4,str(v),12,align='end')
    txt(left-10,195,'k',13,align='end'); txt(left-10,138,'r',13,align='end')
    ymax=int(r[wl-lo:wh-lo+1].max())
    for z in range(wl,wh+1):
        cnt=int(r[z-lo]); col=RED if cnt>=threshold else BLUE
        line(xx(z),204,xx(z),bottom,'#e7eceb')
        if z==target:
            node('rect',x=f'{xx(z)-spacing/2:.2f}',y=196,width=f'{spacing:.2f}',height=190,fill='#fae2dc',opacity=.7)
        hh=52*cnt/ymax
        node('rect',x=f'{xx(z)-spacing*.32:.2f}',y=f'{180-hh:.2f}',width=f'{spacing*.64:.2f}',height=f'{hh:.2f}',fill=col)
        if z in (wl,wh) or ((z-wl)%6==0 and wh-z>=3):
            txt(xx(z),bottom+19,str(z),12,align='middle')
        for kval in (j-i)[n==z]:
            node('circle',cx=f'{xx(z):.2f}',cy=f'{bottom-177*kval/maxk:.2f}',r=2.7 if ymax<25 else 1.45,fill=col)
    line(left,180,right,180,'#71828b')
    txt(left+(right-left)/2,bottom+39,variable,14,align='middle')
    txt(28,447,f'選んだ高さ　{variable} = {target}　　r = {len(pi)}　　k = {int(min(pj-pi))} … {int(max(pj-pi))}',15,RED,bold=True)
    txt(694,447,'淡い等高線は '+', '.join(map(str,guide))+'。棒の高さは各列の点の数。',13)
    ET.ElementTree(svg).write(FIG/(name+'.svg'),encoding='utf-8',xml_declaration=True)


def main():
    if os.getloadavg()[0] > 18:
        raise SystemExit("Load average exceeds 18")
    FIG.mkdir(exist_ok=True); TABLE.mkdir(exist_ok=True)
    counts, geometry, curvature, optrows = [], [], [], []
    details=defaultdict(list)
    def record(*args,**kwargs):
        row,g,c=sample(*args,details=details,**kwargs)
        counts.append(row); geometry.extend(g); curvature.extend(c)
        return row
    for end,data in json.loads(HAND.read_text()).items():
        label='hand'+end
        row=record(label,data['A'],0,int(end),data['K'],figure=end=='55')
        assert row['holes']==0 and row['peak']==data['K']
    grouped=defaultdict(list)
    with (HYP/'figures/solutions.csv').open() as f:
        for row in csv.DictReader(f):
            if row['family']=='optimal':
                grouped[int(row['N'])].append(row)
    for end,rows in sorted(grouped.items()):
        agg=defaultdict(float)
        for source in rows:
            vals=list(map(int,source['A'].split()))
            result,g,c=sample('opt'+str(end),vals,0,end,3,figure=(end==200),details=details)
            assert result['peak']==3 and result['holes']==0 and result['high_levels']==int(source['n_red'])
            for item in g:
                for key in ['eligible','sum_u','near','far']:
                    agg[item['group']+'_'+key]+=item[key]
            for item in c:
                for key in ['eligible','sum_percentile','zero']:
                    agg[f"h{item['h']}_{item['group']}_{key}"]+=item[key]
            if end==200:
                counts.append(result); geometry.extend(g); curvature.extend(c)
        optrows.append(dict(N=end,solutions=len(rows),red_levels=sum(int(x['n_red']) for x in rows),**agg))
    assert sum(len(rows) for rows in grouped.values())==2050
    assert sum(x['red_levels'] for x in optrows)==13308
    W=16383
    squares=[i*i for i in range(math.isqrt(W)+1)]
    record('squares',squares,8192,W,square=True,figure=True)
    x=np.arange(1,W+1,dtype=float)
    prob=np.minimum(1,np.sqrt(np.log1p(x)/x))
    for seed in range(16):
        rng=np.random.default_rng(2601129+seed)
        vals=(np.flatnonzero(rng.random(W)<prob)+1).tolist()
        record('random'+str(seed),vals,8192,W,figure=seed==0)
    for p,d in [(17,1),(11,2)]:
        m=p**(2*d)
        _,source=make_basis(p,d,0,'plain')
        assert set(stage_points(p,d,m-1))==source
    edge=stage_points(17,16,W); other=stage_points(67,16,W)
    assert (len(edge),len(other))==(2136,783)
    record('stage17',edge,8192,W,figure=True,offset=True)
    mixed=exact_orders(edge,other,W)
    with (HYP/'figures/literal_stage_edge.csv').open() as f:
        assert list(map(int,mixed))==[int(z['mixed_pairs']) for z in csv.DictReader(f)]
    csv_out('samples',counts); csv_out('geometry',geometry); csv_out('curvature',curvature)
    csv_out('optima_by_endpoint',optrows)
    for table,rows in details.items():
        csv_out(table,rows)
    print(f"{len(counts)} finite samples, {sum(len(v) for v in grouped.values())} optimal sets, "
          f"5 lattice figures; exact mixed maximum {mixed.max()} at {mixed.argmax()}.")


if __name__ == '__main__':
    main()
