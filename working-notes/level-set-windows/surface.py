"""Two projections of the indexed sum surface, keeping its vertical scale fixed."""
from math import sqrt
from pathlib import Path
from xml.etree import ElementTree as ET

def draw():
    svg=ET.Element('svg',xmlns='http://www.w3.org/2000/svg',width='1010',height='470',viewBox='0 0 1010 470')
    def node(tag,**kw):
        return ET.SubElement(svg,tag,{k.replace('_','-'):str(v) for k,v in kw.items()})
    def txt(x,y,s,size=14,color='#283e4b',anchor='start'):
        node('text',x=x,y=y,font_family='Helvetica, Hiragino Sans, Noto Sans JP, sans-serif',font_size=size,fill=color,text_anchor=anchor).text=s
    node('title').text='The sum 325 on the square sequence before and after the index shear'
    node('rect',x=0,y=0,width=1010,height=470,fill='#fbfcfa')
    txt(26,36,'高さ 325 に並ぶ三つの表現',25)
    txt(26,63,'平方数、0 ≤ i ≤ j ≤ 18。赤い点の高さを保ったまま、右図では各点を番号差 k の行に移す。',15)
    for shear,ox in [(False,175),(True,667)]:
        txt(ox-130,107,'G(i, k) = i² + (i + k)²' if shear else 'F(i, j) = i² + j²',19)
        def project(x,y,z):
            return ox+11.8*x-6.3*y,382-1.8*x-3.0*y-.31*z
        def curve(points,color,width=1,dash=None):
            d=' '.join(('M' if t==0 else 'L')+f'{x:.2f},{y:.2f}' for t,(x,y) in enumerate(points))
            kw={} if not dash else {'stroke_dasharray':dash}
            node('path',d=d,fill='none',stroke=color,stroke_width=width,**kw)
        def coordinates(i,j,z):
            return project(i,j-i if shear else j,z)
        corners=[(0,0),(0,18),(18,18),(0,0)]
        plane=' '.join(f'{x:.1f},{y:.1f}' for x,y in [coordinates(i,j,325) for i,j in corners])
        node('polygon',points=plane,fill='#e5f0ed',opacity=.8,stroke='#bed3ce',stroke_width=1)
        curve([coordinates(i,j,0) for i,j in corners],'#81928f',1.2)
        curve([project(0,0,0),project(0,0,690)],'#a3b2b2')
        txt(ox-7,161,'z',13)
        def trace(samples):
            curve([coordinates(i,j,i*i+j*j) for i,j in samples],'#6c8b9a',1.15)
        for h in range(0,19,2):
            trace([(h,h+(18-h)*m/30) for m in range(31)])
            if shear:
                trace([((18-h)*m/30,(18-h)*m/30+h) for m in range(31)])
            else:
                trace([(h*m/30,h) for m in range(31)])
        vals=[1+(sqrt(325/2)-1)*m/180 for m in range(181)]
        curve([coordinates(i,sqrt(325-i*i),325) for i in vals],'#ad3027',2.8)
        for i,j in ((1,18),(6,17),(10,15)):
            x,y=coordinates(i,j,325)
            curve([coordinates(i,j,0),(x,y)],'#bb776b',1,'3 3')
            node('circle',cx=x,cy=y,r=4.3,fill='#ad3027',stroke='white',stroke_width=.8)
        # Axes shown at the base; the order restriction clips the surface footprint.
        curve([project(0,0,0),project(19,0,0)],'#899c9b')
        txt(*project(19.3,0,0),'i',15)
        txt(*project(-1,18.5,0),'k' if shear else 'j',15)
        txt(ox-3,402,'0',13)
        txt(ox-130,439,'対応する行　k = 17, 11, 5' if shear else '格子点　(1, 18), (6, 17), (10, 15)',15,'#ad3027')
    ET.ElementTree(svg).write(Path(__file__).resolve().parent/'figures/surface.svg',encoding='utf-8',xml_declaration=True)
if __name__=='__main__':
    draw()
