"""Compare index differences and curvature ranks for representations at red heights."""
import csv
from pathlib import Path
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parent
RED = "#ad332e"
BLUE = "#277389"


def read_table(name):
    with (ROOT/"tables"/name).open() as source:
        return list(csv.DictReader(source))


def metrics():
    result = {}
    for row in read_table("geometry.csv"):
        result[row["model"],0,row["group"]] = float(row["sum_u"])/int(row["eligible"])
    for row in read_table("curvature.csv"):
        if int(row["eligible"]):
            result[row["model"],int(row["h"]),row["group"]] = (
                float(row["sum_percentile"])/int(row["eligible"]))
    optima = read_table("optima_by_endpoint.csv")
    for group in ("red", "other"):
        for h in (0,1,2):
            prefix = (f"h{h}_" if h else "")+group+"_"
            stat = "sum_percentile" if h else "sum_u"
            result["all",h,group] = (sum(float(row[prefix+stat]) for row in optima)/
                                     sum(float(row[prefix+"eligible"]) for row in optima))
    return result


def draw():
    values = metrics()
    root = ET.Element("svg",xmlns="http://www.w3.org/2000/svg",width="1020",height="432",
                      viewBox="0 0 1020 432",role="img")
    def node(tag, **attrs):
        return ET.SubElement(root,tag,{k.replace("_","-"):str(v) for k,v in attrs.items()})
    def label(x,y,value,size=15,anchor="start",color="#233d45"):
        node("text",x=x,y=y,text_anchor=anchor,fill=color,font_size=size,
             font_family="Helvetica, Hiragino Sans, Noto Sans JP, sans-serif").text=value
    def line(x,y,x2,y2,col,w=1):
        node("line",x1=x,y1=y,x2=x2,y2=y2,stroke=col,stroke_width=w)
    node("title").text="番号差と離散曲率　多重度の高い和の表現とその他の表現"
    node("rect",x=0,y=0,width=1020,height=432,fill="#fbfcfa")
    label(25,37,"赤い高さに集まる表現の位置",25)
    label(25,67,"各点は該当する表現の平均。番号差は対角に近いほど小さく、曲率順位は中央が 0.5。")
    node("circle",cx=43,cy=99,r=5,fill=RED)
    label(55,104,"赤い高さ",14)
    node("circle",cx=164,cy=99,r=5,fill="#fbfcfa",stroke=BLUE,stroke_width=2)
    label(176,104,"その他の高さ",14)
    models = [("all","全 2,050 最適集合"),("hand55","有限最適　N = 55"),
              ("opt200","有限最適　N = 200"),("squares","平方数"),
              ("random0","ランダム基底　標本 0"),("stage17","定理 L の一段")]
    chart_titles = ["番号差 u の平均", "曲率順位　刻み 1", "曲率順位　刻み 2"]
    for h, title in enumerate(chart_titles):
        left = 215+265*h
        width = 225
        transform = lambda z: left+width*(z-.35)/.30
        label(left+width/2,142,title,16,"middle")
        for val in (.35,.40,.45,.50,.55,.60,.65):
            x=transform(val)
            line(x,162,x,361,"#c4cecd" if val==.50 else "#e3e9e6")
            label(x,385,f"{val:.2f}",12,"middle")
        for k,(name,japanese) in enumerate(models):
            y=178+k*34
            if h==0:
                label(25,y+5,japanese,14)
            red = transform(values[name,h,"red"])
            blue = transform(values[name,h,"other"])
            line(red,y,blue,y,"#8a9c9e",2)
            node("circle",cx=blue,cy=y,r=6.2,fill="#fbfcfa",stroke=BLUE,stroke_width=2)
            node("circle",cx=red,cy=y,r=4.1,fill=RED)
    label(25,417,"曲率は同じ模型・同じ高さ帯で順位化。平方数では全て同順位なので赤い点と青い輪が重なる。",14)
    ET.ElementTree(root).write(ROOT/"figures/red_geometry.svg",encoding="utf-8",xml_declaration=True)


if __name__ == "__main__":
    draw()
