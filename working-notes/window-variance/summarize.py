"""Build the standalone logarithmic figure and tables from the recorded counts."""
import os
for name in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","VECLIB_MAXIMUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[name] = "1"
import csv
import math
from collections import defaultdict
from html import escape
from pathlib import Path
from statistics import median
import numpy as np

ROOT = Path(__file__).resolve().parent
def read(name):
    with (ROOT/name).open() as f:
        return list(csv.DictReader(f, delimiter="\t"))

raw = read("curves.tsv")
models = read("models.tsv")
by = defaultdict(lambda: defaultdict(list))
for r in raw:
    by[r["model"]][int(r["L"])].append(r)
meta = {r["model"]:r for r in models}
primes = (13,29,53,101,197,397,797,1597)

def val(s,L,key="F"):
    return median(float(r[key]) for r in by[s][L])

def fmt(x):
    return f"{x:.4g}" if abs(x)<1e5 else f"{x:.5g}"

def overview():
    panels=[
        ("Random sets", [("random2","c = 2"),("random3","c = 3"),("random4","c = 4"),("erdoslog","log-density basis")]),
        ("Thin self-sum prefixes", [("prefix4","cap 4"),("prefix5","cap 5"),("prefix6","cap 6"),("anneal17","anneal 17")]),
        ("The same set, p = 1597", [("cyc1597","cyclic"),("lift1597","integer"),("adjust","integer, slope removed")]),
        ("Two-set sums", [("witness_4_1","(K,d) = (4,1)"),("witness_6_2","(6,2)"),("rankstage","rank stage"),("digits","digit split")]),
        ("Four Ruzsa–Tang blocks", [("tang","integer basis fragment")]),
        ("Sparse exceptional residues", [(f"quiet{i}",f"q = 2^{i}") for i in (16,20,24,35)])]
    palette=["#176b8f","#ae481a","#218566","#8553a3"]
    out=['<svg xmlns="http://www.w3.org/2000/svg" width="1180" height="1110" viewBox="0 0 1180 1110" role="img" aria-labelledby="title desc">',
         '<title id="title">Window variance divided by mean, on logarithmic axes</title>',
         '<desc id="desc">Six panels show full window-length curves. Each dot measures all integer starts from N to 2N. The digit-split zero is on a separate strip.</desc>',
         '<rect width="1180" height="1110" fill="white"/>',
         '<g font-family="Arial,Helvetica,sans-serif" fill="#20343c">']
    def txt(x,y,t,size=13,anchor="start",bold=False):
        out.append(f'<text x="{x:.1f}" y="{y:.1f}" text-anchor="{anchor}" font-weight="{600 if bold else 400}" font-size="{size}">{escape(str(t))}</text>')
    def line(x1,y1,x2,y2,color,width=1):
        out.append(f'<line x1="{x1:.2f}" y1="{y1:.2f}" x2="{x2:.2f}" y2="{y2:.2f}" stroke="{color}" stroke-width="{width}"/>')
    txt(25,32,"Window variance / mean",24,bold=True)
    txt(25,55,"Ordered sums, integer starts in [N, 2N]. Both axes logarithmic. Random curves show medians across 16 realizations.",14)
    for idx,(title,series) in enumerate(panels):
        ox,oy=22+588*(idx%2),88+338*(idx//2)
        txt(ox,oy,title,19,bold=True)
        lines=[]
        for j,(s,label) in enumerate(series):
            key='lift1597' if s=='adjust' else s
            field="detrended_F" if s=="adjust" else "F"
            lines.append([(L,val(key,L,field)) for L in sorted(by[key])])
            x,y=ox+(j%2)*247,oy+22+17*(j//2)
            line(x,y-4,x+19,y-4,palette[j],2.5)
            txt(x+25,y,label,12)
        xp,yp=ox+63,oy+56
        w,h=474,192
        mx=max(math.log2(x) for series_data in lines for x,y in series_data)
        ys=[math.log10(y) for series_data in lines for x,y in series_data if y>0]
        lo,hi=math.floor(min(ys)-.03),math.ceil(max(ys)+.03)
        xmap=lambda x:xp+w*math.log2(x)/mx
        ymap=lambda y:yp+h*(hi-math.log10(y))/(hi-lo)
        for e in range(lo,hi+1,max(1,math.ceil((hi-lo)/6))):
            y=ymap(10**e)
            line(xp,y,xp+w,y,"#d9e2e3",.8)
            txt(xp-8,y+4,f"10^{e}" if abs(e)>2 else f"{10**e:g}",12,"end")
        step=max(1,math.ceil(mx/5))
        for k in range(0,math.floor(mx)+1,step):
            x=xmap(2**k)
            line(x,yp,x,yp+h,"#e3eaeb",.8)
            txt(x,yp+h+16,str(2**k) if k<=10 else f"2^{k}",12,"middle")
        line(xp,yp,xp,yp+h,"#53686e")
        line(xp,yp+h,xp+w,yp+h,"#53686e")
        for j,data in enumerate(lines):
            pos=[(xmap(x),ymap(y)) for x,y in data if y>0]
            if not pos:
                line(xp,yp+h+48,xmap(data[-1][0]),yp+h+48,palette[j],2)
                txt(xp-8,yp+h+52,"0",12,"end")
                continue
            points=" ".join(f"{x:.2f},{y:.2f}" for x,y in pos)
            out.append(f'<polyline fill="none" stroke="{palette[j]}" stroke-width="2" points="{points}"/>')
            for x,y in pos:
                out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="2.4" fill="{palette[j]}"/>')
        txt(xp+w/2,yp+h+34,"Window length L",12,"middle")
    out+=['</g>','</svg>']
    (ROOT/'curves.svg').write_text("\n".join(out)+"\n")


doc=[]
def para(x):
    doc.extend([x,""])

def table(headers,rows):
    doc.extend(["|"+"|".join(headers)+"|","|"+"|".join("---" for _ in headers)+"|"])
    for row in rows:
        doc.append("|"+"|".join(str(x) for x in row)+"|")
    doc.append("")

def full_table(title, names, labels):
    para("### "+title)
    table(["$L$"]+labels, ([L]+[fmt(val(s,L)) if L in by[s] else "—" for s in names]
                            for L in sorted({L for s in names for L in by[s]})))

overview()
para("# 和の窓分散の全曲線")
para(f"全{len(models)}標本、{len(raw):,}行。表は $F=V/\\mu$、図は両対数。全行の $L,\\mu,V,F,V/L,\\log_2L,\\log_2F$ は [curves.tsv](curves.tsv)、被覆穴・表現数範囲・二乗平均は [models.tsv](models.tsv) に収録した。")
para("![6種類の実験の窓長対正規化分散。桁分割の零は別段。](curves.svg)")
para("## 規約と再現")
para(r"順序付き・対角込み。開始点は両端込みの \(N+1\) 個で、窓は \([n,n+L)\)。\(V\) は母分散（分母 \(N+1\)）。長さは \(1,2,4,\ldots\) と終点 \(N\)。使用する最後の表現数は \(r(3N-1)\)。巡回と整数は同じ \(N=\lfloor m/4\rfloor\)・同じ開始点。桁分割の \(\log_2F=-\infty\) は図の独立した零の線で示す。表の「—」はその標本で指定した長さに含まれないことを表す。")
para("作業フォルダで次を実行する。numpy のほかは標準ライブラリで動作する。計数で使う数値ライブラリは1スレッド。")
para("~~~sh\npython3 -B curves.py\npython3 -B summarize.py\n~~~")
para(r"[fixtures.json](fixtures.json) は接頭辞・混合対の実座標と今回の焼きなましの出力を含む。元の兄弟ディレクトリがある環境で1本目に --refresh-fixtures を付けると、接頭辞を読み直し、元の実行ファイルで焼きなましを再実行する。FFT は線形畳み込みを零埋めし、丸め誤差・総表示数を検査する。\(p=13\) では全順序対と全窓を別実装で照合した。巨大な静かな例は例外位置だけで厳密に数えた。[計数スクリプト](curves.py)・[集計・描画](summarize.py)")
para("## 同じ集合で巡回と整数を変えた結果")
para(r"Ruzsa 型の巡回基底の式は [定理2](THEOREM.md)。\(L_2\) は、それ以降の全測定長で \(F_{\rm int}\ge2F_{\rm cyc}\) が続いた最初の長さ。\(L_p\) は \(p\) に対数距離で最も近い測定長。最終列は \(L=N\) での実測を漸近係数 \(27/32\) と比較するための値。")
cr=[]
for p in primes:
    cs,ins=f"cyc{p}",f"lift{p}"
    ls=sorted(by[cs]); n=ls[-1]
    tw=next(x for x in ls if all(val(ins,y)>=2*val(cs,y) for y in ls if y>=x))
    lp=min(ls,key=lambda L:abs(math.log(L/p)))
    cr.append([p,p*p,n,f"{meta[cs]['cyclic_min']}–{meta[cs]['cyclic_max']}",tw,lp,
               fmt(val(cs,lp)),fmt(val(ins,lp)),fmt(val(cs,n)),fmt(val(ins,n)),fmt(val(ins,n)/n)])
table(["$p$","$m$","$N$","巡回全域の $r$","$L_2$","$L_p$","巡回 $F(L_p)$","整数 $F(L_p)$","巡回 $F(N)$","整数 $F(N)$","整数 $F(N)/N$"],cr)
para(r"整数側には \(r(j)\simeq(|A|/m)^2(j+1)\) という粗視化した平均密度の傾きがある。補助量 \(\operatorname{Var}_n(S-(|A|/m)^2Ln)/\mu\) を全長で同じTSVの detrended_F に記録した。傾きは入力の点数だけで決まる。\(p=1597,\ L=2048\) で巡回 0.4627、整数 2430、傾きを引くと 5.035。\(L=N\) では順に 0.03361、596237、1572。整数の \(F(N)/N\) は0.9351で、極限 \(27/32=0.84375\) との差が残る。")
para(r"同じ \(N,L\) のまま巡回の開始点を全 \(m\) 個に広げた対照も計った。定理2で得た原点の項の分解から、\(L/p\to\infty\) では全周期の \(F\) は \(1-L/m+o(1)\)。指定区間の \(F\to0\) と両立する。全長の値と、原点の項を引いた全周期分散を別表に収録した。[全周期対照](cyclic_control.tsv)")
table(["$p$","$L=N$","指定区間の巡回 $F$","全周期の巡回 $F$","全周期の漸近模型 $1-N/m$"],
      ([p,r["L"],fmt(val(f"cyc{p}",int(r["L"]))),fmt(float(r["full_F"])),fmt(float(r["single_spike_prediction"]))]
       for r in read("cyclic_control.tsv") if (p:=int(r["p"])) in (53,197,797,1597) and int(r["L"])==p*p//4))
para(r"両対数座標の抜粋。零の対数は \(-\infty\)。全標本・全長の対応列は生データの log2L, log2F である。")
table(["$L$","$\\log_2 L$","$\\log_2F$ 巡回 1597","$\\log_2F$ 整数 1597","$\\log_2F$ 桁分割"],
      ([L,fmt(math.log2(L)),fmt(math.log2(val("cyc1597",L))),fmt(math.log2(val("lift1597",L))),"−∞"]
       for L in (1,2,16,256,2048,65536)))
para("## ランダム対照と基底")
para(r"独立に整数 \(x\ge1\) を確率 \(\min(1,c/(2\sqrt x))\) で採る3種は \(\mathbb E A(x)\sim c\sqrt x\) の薄い対照で、全被覆は仮定しない。対数補正列は確率 \(\min(1,\sqrt{\log(1+x)/x})\)。後者は確率1で漸近基底になる。実際、\(j<n/2\) の異なる \(\{j,n-j\}\) は独立で、固定 \(\delta>0\) について \(\delta n\le j<n/2\) で両側を採る確率の和は \((\int_\delta^{1/2}(u(1-u))^{-1/2}du+o(1))\log n\)。係数は \(\delta\downarrow0\) で \(\pi/2>1\) となり、穴の確率が可算和可能。各モデルとも \(N=65536\)、乱数種16本。各標本の自分の平均を引いてから \(F\) の中央値を取った。")
table(["モデル","穴率の中央値（[N,3N)）","$F(1)$ 中央値","$F(N)$ 第1四分位","中央値","第3四分位"],
      ([s,fmt(median(int(r["holes"])/(2*int(r["N"])) for r in models if r["model"]==s)),
        fmt(val(s,1)),*[fmt(x) for x in np.quantile([float(a["F"]) for a in by[s][65536]], [.25,.5,.75])]]
       for s in ("random2","random3","random4","erdoslog")))
para(r"\(L=1\) の約2は非対角表示が二本ずつ現れる計数と整合する。長窓では同じ集合点を共用する和や標本内の密度差も入り、薄い独立モデルでも中央値は一定にとどまらない。")
para("## 有限接頭辞・順位対・二乗平均有界の構成")
para(r"自己和の cap 4、5 は手元の全列挙で最長が証明された接頭辞。cap 6、7 は打ち切り探索の最良記録。二集合の \((K,d)\) は全和上限と順位幅で、元ファイルの座標をそのまま使った。各 \(N=\lfloor H/3\rfloor\) はファイルが報告する被覆終点 \(H\) から決めた。新しい焼きなましは prefix 96、50,000 ステップ、8ラウンド、3種の種。全和上限・接頭辞被覆を再検査した。[旧自己和探索](../20261129-0543_et_logbarrier/EXPERIMENT.md)・[混合対の証人](../20261129-0543_et_bounded_gap/evidence)")
table(["標本","$N$","各側点数","座標から再計数した被覆 [0,H'] の H'","全和の最大"],
      ([s,meta[s]["N"],f'{meta[s]["size"]}/{meta[s]["second_size"]}', meta[s]["prefix_end"],meta[s]["peak_all"]]
       for s in by if s.startswith(("prefix","witness","anneal"))))
para(r"桁分割は \(\sum_{j<9}\epsilon_j4^j\)（各 \(\epsilon_j=0,1\)）とその2倍。和は \([0,4^9)\) を一意に覆う。小型順位段は PAPER2 の局所式の \((P,Q,M,G,Z)=(16,9,5,48,32), X=720\) で、各側1584点、実順位幅6、ずれ12種。原式を各 \(y\) から構成した。既報の \([16X,20X]\) で \(r=13\)–106 を再現した。ここの窓分散では \(N=8X\) と \(16X\) をそれぞれ指定し、全域を直接計数した。[PAPER2 の構成](../../RESULTS/et_paper2_20261129/PAPER2.md)・[小型段の先行検算](../20261129-0959_et_fuchs2/CHECK.md)")
para(r"Ruzsa の二乗平均有界基底は Tang の明示版で小型化した。各 \(p=149,173,197,229\) で \(V_p=\{x+2p[kx^2]_p:0\le x<p,\ k=3,4,6\}+\{0,2p^2-p,2p^2,2p^2+p\}\)。\(t=\lfloor3p^2/4\rfloor\) として \(V_p+t\) を順に併合し、補題1の被覆と補題6のエネルギー増分上限を整数で検査した。保証区間 \([4p^2+2t,6p^2+2t)\) が重なり \([122104,393306)\) を覆う。\(N=122104\) では全測定窓の和の位置で \(73\le r\le484\)、\([N,3N)\) の \(r^2\) 平均は85505.4。[Tang 補題1,6](https://doi.org/10.1017/S0004972708000075)・[4段の検算値](tang_stages.tsv)")
para(r"この四段は、二乗平均有界な漸近基底の実際の有限部分として保てる。四段で使った点集合を \(X_0\) とし、Tang の証明で十分大きな将来の素数 \(p_1\) を \(p_1^2/2>3N,\ p_1>|X_0|\) かつ \(p_1^2/2>\max X_0\) と選ぶ。同論文の素数列・補題6で \(|X_j|=O(p_j)\)、エネルギー増分 \(O(p_j^2)\)、幾何増大より総エネルギー \(O(p_j^2)\)。新点の最小値が \(p_j^2/2\) より大きく、被覆区間 \([6p_j^2,7p_j^2)\) が重なるため、十分先の全被覆と二乗平均有界が成立する。小さい四段ではそれぞれの実区間の重なりを使った。Tang が大きな素数に使う狭い比率をこの四つに仮定していない。")
para("## 下界との数値比較")
para(r"定理1の下界は \(V/L\ge u_L^2/4096\) となる観測尺度の存在で、\(u_L=1\) の基準値は 0.00024414。下表は同じ実座標を保ち、\(N=2^j\) または主測定の \(N\) で \(4L\le N\le N_{\rm main}\)、\([N,2N+L)\) に穴がないものを走査した。最小・最大はいずれも \(V/L\)。これらの有限値で定理の開始尺度は検証できない。混合対では \(u_L\) も異なる。桁分割は仮定外の零対照。[全走査](scale_checks.tsv)")
table(["標本","$L$","尺度数","最小 $V/L$","最大 $V/L$","最大の $N$"],
      ([r["model"],r["L"],r["scales"],fmt(float(r["min_V_per_L"])),fmt(float(r["max_V_per_L"])),r["argmax_N"]]
       for r in read("scale_checks.tsv") if r["L"] in ("16","256")))
para(r"定理3の静かな段は \(O=\{0\}, B=1, M=32\)。\(q=2^{16},2^{20},2^{24}\) と、証明の初段そのものの \(q=32^7=2^{35}\) を計った。補助3例も \(q>2(4M)^2\) を満たし、高点間隔、二乗和の一意性、被覆を直接確認できる。\(H+H,\ O+H,\ (D+h_j)\cap(D+h_{j+1})\) の超過を列挙し、各超過が入る開始点区間の両端を掃引した。平均・分散の分子は任意精度整数。最小例の全窓長を密な線形畳み込みとも照合し、旧点が5個ある別段でも全被覆・上限8・例外剰余を確かめた。例えば \(q=2^{35}, L=256\) の \(F=5.06\times10^{-7}\)。")
para("## 全窓長の表")
para("表は窓長の昇順、値は有効数字原則4桁。巡回系列は素数ごとに巡回／整数の順に組にした。")
full_table("独立乱択（16標本の中央値）",["random2","random3","random4","erdoslog"],["c=2","c=3","c=4","対数補正"])
full_table("自己和接頭辞と今回の焼きなまし",["prefix4","prefix5","prefix6","prefix7","anneal17","anneal73","anneal203"],["cap 4","cap 5","cap 6","cap 7","種 17","種 73","種 203"])
sn=[s for s in by if s.startswith("witness_")]
full_table("全和上限・順位幅をもつ二集合",sn,[s.replace("witness_","").replace("_",",") for s in sn])
for grp in (primes[:4],primes[4:]):
    full_table("巡回と整数　"+"・".join(map(str,grp)),[f"{k}{p}" for p in grp for k in ("cyc","lift")],
               [f"{p} {k}" for p in grp for k in ("巡回","整数")])
full_table("桁分割・小型順位段・Ruzsa–Tang",["digits","rankstage","rankstage16X","tang"],["桁分割","順位段 8X","順位段 16X","Tang 4段"])
full_table("静かな段",["quiet16","quiet20","quiet24","quiet35"],["q=2^16","q=2^20","q=2^24","q=2^35"])
(ROOT/"CURVES.md").write_text("\n".join(doc)+"\n")
