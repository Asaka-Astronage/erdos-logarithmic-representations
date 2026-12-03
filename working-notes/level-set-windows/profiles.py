"""Continuous log-periodic example and its integer approximation."""
import os
for key in ("OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS","OMP_NUM_THREADS"):
    os.environ[key] = "1"
import cmath
import csv
import math
from pathlib import Path
from xml.etree import ElementTree as ET
import numpy as np
from scipy.special import loggamma

ROOT=Path(__file__).resolve().parent
omega, eps, baseline = 2., .1, 1.055
scale = math.sqrt(2*baseline/math.pi)
def beta(x,y):
    return cmath.exp(loggamma(x)+loggamma(y)-loggamma(x+y))
s=.5+omega*1j
b1=beta(s,.5)/math.pi
b2=beta(s,s)/math.pi
b0=beta(s,s.conjugate()).real/math.pi
logt0=(math.pi-cmath.phase(b1))/omega

def density(logt,prefix=False):
    z=np.exp(omega*1j*logt)
    q1,q2=(1+omega*1j,1+2*omega*1j) if prefix else (1,1)
    return baseline*(1+2*eps*(b1*z/q1).real+eps**2/2*(b0+(b2*z*z/q2).real))

def inv_profile(y):
    # Integral of a v^(-1/2)(1+epsilon*cos(omega log v)).
    return scale*np.sqrt(y)*(2+eps*((.5*np.cos(omega*np.log(y))+
                        omega*np.sin(omega*np.log(y)))/(.25+omega**2)))

def values(last):
    idx=np.arange(1,math.ceil(inv_profile(last+2))+2)
    lower=(idx/(2*scale*(1+eps)))**2
    upper=(idx/(2*scale*(1-eps)))**2
    for _ in range(48):
        middle=(lower+upper)/2
        left=inv_profile(middle)<idx
        lower=np.where(left,middle,lower)
        upper=np.where(left,upper,middle)
    # Double precision can straddle an integer at large indices. Flag ambiguities.
    unsure=int(np.sum(np.floor(lower)!=np.floor(upper)))
    floors=np.r_[0,np.floor((lower+upper)/2).astype(np.int64)]
    ranks=np.arange(len(floors))
    return ranks+np.maximum.accumulate(floors-ranks), unsure

def pairs_le(a,z):
    i=np.arange(np.searchsorted(2*a,z,'right'))
    return int(np.sum(np.searchsorted(a,z-a[i],'right')-i))

def data():
    rows=[]
    for ell in range(2,7):
        t=math.exp(logt0+math.pi*ell)
        low=math.ceil(t*math.exp(-.2));high=math.floor(t*math.exp(.2));length=high-low+1
        a,ambiguous=values(high)
        prefix=pairs_le(a,high);shell=prefix-pairs_le(a,low-1)
        support=''
        if high<=3_000_000:
            hits=np.zeros(length,dtype=bool)
            for i in range(np.searchsorted(2*a,high,'right')):
                j=max(i,np.searchsorted(a,low-a[i]))
                end=np.searchsorted(a,high-a[i],'right')
                hits[a[i]+a[j:end]-low]=True
            support=int(hits.sum())
        ideal=(high*density(math.log(high),True)-(low-1)*density(math.log(low-1),True))/length
        rows.append(dict(ell=ell,lo=low,hi=high,length=length,total_pairs_to_hi=prefix,
                        prefix_mean=prefix/(high+1),shell_pairs=shell,shell_mean=shell/length,
                        continuous_shell_mean=ideal,covered=support,
                        holes=length-support if support!='' else '',ambiguous_floors=ambiguous))
    with (ROOT/'tables/log_periodic.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,list(rows[0]));w.writeheader();w.writerows(rows)
    return rows

def figure():
    svg=ET.Element('svg',xmlns='http://www.w3.org/2000/svg',width='920',height='390',viewBox='0 0 920 390')
    def add(tag,**attrs):
        return ET.SubElement(svg,tag,{k.replace('_','-'):str(v) for k,v in attrs.items()})
    def text(x,y,t,size=14,col='#2b4149',align='start'):
        add('text',x=x,y=y,font_size=size,font_family='Helvetica, Hiragino Sans, Noto Sans JP, sans-serif',fill=col,text_anchor=align).text=t
    def line(x,y,xx,yy,col,w=1):
        add('line',x1=x,y1=y,x2=xx,y2=yy,stroke=col,stroke_width=w)
    add('title').text='A deficit of levels despite a cumulative surplus'
    add('rect',x=0,y=0,width=920,height=390,fill='#fbfcfa')
    text(30,37,'高さを 1 増やしたときの面積',24)
    text(30,62,'滑らかな凸模型の 1 周期。赤い曲線が 1 を下回る帯では、少なくとも一部の整数が抜ける。',15)
    left,right,top,bottom=72,625,98,307
    def X(v): return left+(v+.5)*(right-left)
    def Y(v): return bottom-(v-.95)/.20*(bottom-top)
    band=.2/math.pi
    add('rect',x=X(-band),y=top,width=X(band)-X(-band),height=bottom-top,fill='#f8dfd8')
    for val in (.95,1.,1.05,1.1,1.15):
        line(left,Y(val),right,Y(val),'#9ba9a5' if val==1 else '#dce2df')
        text(left-10,Y(val)+4,f'{val:.2f}',13,align='end')
    for t in [-.5,-.25,0,.25,.5]:
        line(X(t),top,X(t),bottom,'#e4e9e5')
        text(X(t),bottom+22,f'{t:g}',13,align='middle')
    x=np.linspace(-.5,.5,600)
    for pre,color in [(False,'#b53a2a'),(True,'#184f77')]:
        y=density(logt0+math.pi*x,pre)
        d=' '.join(('M' if k==0 else 'L')+f'{X(xv):.2f},{Y(yv):.2f}' for k,(xv,yv) in enumerate(zip(x,y)))
        add('path',d=d,fill='none',stroke=color,stroke_width=2.9)
    text(348,356,'log(t / T) / π',15,align='middle')
    for y,col,lab in [(135,'#b53a2a','帯の密度　D(t)'),(172,'#184f77','0 からの平均　V(t) / t')]:
        line(663,y,687,y,col,3);text(697,y+4,lab,15,col)
    add('rect',x=663,y=207,width=22,height=15,fill='#f8dfd8')
    text(697,220,'手証明で選んだ帯',15)
    text(663,263,'T は exp(π) 倍ごとに現れる。',13)
    text(663,285,'横軸は高さの対数。',13)
    ET.ElementTree(svg).write(ROOT/'figures/profile.svg',encoding='utf-8',xml_declaration=True)

if __name__=='__main__':
    if os.getloadavg()[0]>18:
        raise SystemExit('Load average exceeds 18')
    figure()
    for row in data():
        print(row)
