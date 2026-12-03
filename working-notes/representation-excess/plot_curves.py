"""Render two aligned log-x plots of the saved measurements, as standalone SVG."""
from collections import defaultdict
import csv
from math import log10
from xml.etree.ElementTree import Element, SubElement, ElementTree

with open("greedy.tsv") as data:
    rows = list(csv.DictReader(data,delimiter="\t"))
by_method = defaultdict(list)
for row in rows: by_method[row["method"]].append(row)
finals = [r for r in rows if int(r["N"])==1_000_000]
best_peak = min(finals,key=lambda r:(int(r["max_N"]),int(r["m"])))
best_ratio = min(finals,key=lambda r:int(r["m"]))
series=[("original_peak","元の最大値優先","#8750a2"),
        (best_peak["method"],"百万で最大表現数が最小のうち最少の元","#087d72"),
        (best_ratio["method"],"百万で個数比が最小","#c84e27")]
n_values = sorted(set(int(r["N"]) for r in rows))
svg=Element("svg",xmlns="http://www.w3.org/2000/svg",width="1000",height="506",viewBox="0 0 1000 506",role="img")
SubElement(svg,"title").text="整数を一つずつ追加する貪欲法の個数比と最大表現数"
SubElement(svg,"desc").text="横軸は被覆した上端の対数。薄い帯は全実行の最小から最大。色線は同一の実行を追う。"
def element(name,**args):
    return SubElement(svg,name,{k.replace("_","-"):str(v) for k,v in args.items()})
def word(x,y,txt,size=14,anchor="start",color="#263746",weight=400):
    e=element("text",x=x,y=y,font_size=size,text_anchor=anchor,fill=color,font_weight=weight,
              font_family="Hiragino Sans, Noto Sans CJK JP, sans-serif")
    e.text=txt
def line(x1,y1,x2,y2,color,width=1):
    element("line",x1=x1,y1=y1,x2=x2,y2=y2,stroke=color,stroke_width=width)
def points(coords):
    return " ".join(f"{x:.2f},{y:.2f}" for x,y in coords)

element("rect",x=0,y=0,width=1000,height=506,fill="white")
word(38,42,"被覆の上端を伸ばしたときの個数比と最大表現数",22,weight=600)
word(38,72,f"{len(finals)} 実行。各上端まで処理した時点で集計。",14)
def panel(left,key,lo,hi,ticks,title):
    top,bottom,width=142,360,389
    def x(n): return left+(log10(n)-2)*width/4
    def y(v): return bottom-(v-lo)*(bottom-top)/(hi-lo)
    word(left,117,title,16,weight=600)
    for v in ticks:
        line(left,y(v),left+width,y(v),"#dbe1e5")
        word(left-10,y(v)+5,f"{v:g}",13,"end")
    for n,label in zip([100,1000,10000,100000,1000000],["10²","10³","10⁴","10⁵","10⁶"]):
        line(x(n),top,x(n),bottom,"#edf0f2")
        word(x(n),bottom+24,label,13,"middle")
    bounds=[]
    for n in n_values:
        values=[float(r[key]) for r in rows if int(r["N"])==n]
        bounds.append((n,min(values),max(values)))
    coords=[(x(n),y(mn)) for n,mn,_ in bounds]+[(x(n),y(mx)) for n,_,mx in reversed(bounds)]
    element("polygon",points=points(coords),fill="#dbe2e8",fill_opacity=0.73)
    for name,_,color in series:
        pts=[(x(int(r["N"])),y(float(r[key]))) for r in by_method[name]]
        element("polyline",points=points(pts),fill="none",stroke=color,stroke_width=2.5,stroke_linejoin="round")
        for xx,yy in pts: element("circle",cx=xx,cy=yy,r=2.4,fill=color)
    word(left+width/2,bottom+48,"被覆の上端 N",13,"middle")
panel(65,"W_pos",1.1,2.9,[1.25,1.5,1.75,2,2.25,2.5,2.75],"正の元の個数 ÷ √(2N)")
panel(548,"max_N",1,23,[2,6,10,14,18,22],"N 以下での最大表現数（順序なし）")
for (name,label,color),xx in zip(series,[40,263,680]):
    line(xx,445,xx+26,445,color,3)
    word(xx+33,450,label,13)
element("rect",x=40,y=468,width=26,height=11,fill="#dbe2e8")
word(73,479,"全実行の範囲。上下端を与える実行は N によって変わる。",13)
ElementTree(svg).write("curves.svg",encoding="utf-8",xml_declaration=True)
