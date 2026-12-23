"""Vector diagrams for the guided proof. Requires ReportLab."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from math import atan2, cos, sin
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
fonts=Path('/usr/share/fonts/truetype/liberation')
for name,file,alt in [('GuideRegular','LiberationSans-Regular','Vera'),
                      ('GuideBold','LiberationSans-Bold','VeraBd'),
                      ('GuideItalic','LiberationSerif-Italic','VeraIt')]:
    f=fonts/(file+'.ttf')
    pdfmetrics.registerFont(TTFont(name,str(f) if f.exists() else alt+'.ttf'))
ink,green,red,grey = "#152F4B","#006659","#973C28","#465E72"
ice,mint,rose = "#E7EFF8","#DDF4EC","#FBE9DF"
def new(name, title, h):
    global c
    c=canvas.Canvas(str(Path(__file__).with_name(name+'.pdf')),pagesize=(445,h),invariant=1,initialFontName='GuideRegular')
    c.setTitle(title)
    c.setAuthor("")
def label(x,y,s,fg=ink,font='GuideRegular',size=10):
    c.setFillColor(HexColor(fg)); c.setFont(font,size)
    c.drawCentredString(x,y,s)
def block(x,y,w,h,bg):
    c.setFillColor(HexColor(bg))
    c.roundRect(x,y,w,h,4,stroke=0,fill=1)
def arrow(x,y,z,w,fg=grey):
    c.setLineWidth(.95); c.setStrokeColor(HexColor(fg))
    c.line(x,y,z,w)
    ang=atan2(w-y,z-x)
    for d in [ang+.52,ang-.52]:
        c.line(z,w,z-5*cos(d),w-5*sin(d))
def finish():
    c.showPage(); c.save()
new('composition','Composing two enumeration operators',93)
for x,w,bg,fg,s,desc in [(2,112,ice,ink,'Y','infinite subset of B'),(168,109,mint,green,'B','new representative'),(331,112,ice,ink,'A','original set')]:
    block(x,35,w,50,bg)
    label(x+w/2,61,s,fg,'GuideItalic',18)
    label(x+w/2,44,desc,fg)
for x,s in [(120,'U'),(283,'V')]:
    arrow(x,55,x+42,55)
    label(x+21,64,s,ink,'GuideItalic',14)
c.setLineWidth(.9); c.setStrokeColor(HexColor(green))
c.line(58,30,58,13); c.line(58,13,151,13)
c.line(294,13,387,13); arrow(387,13,387,30,green)
label(222,10,'J runs U and then V',green,'GuideBold',10.5)
finish()
new('reset-copy','Two extensions and their shared inputs',140)
def state(x,y,name,out=False,added=False):
    label(x+6,y-4,name,ink,'GuideItalic',17)
    for j,(s,fg,bg) in enumerate([('C',ink,ice),('E',red if out else ink,rose if out else ice),('D',green,mint)]):
        if j==2 and not added: continue
        u=x+23+53*j
        block(u,y-18,50,36,bg)
        label(u+25,y+1,s,fg,'GuideItalic',14.5)
        label(u+25,y-11,'excluded' if j==1 and out else ('new' if j==2 else 'in'),fg,'GuideRegular',9)
state(1,113,'q'); state(1,27,'r',True)
state(259,113,'u',False,True);state(259,27,'t',True,True)
arrow(103,90,103,50)
label(57,67,'reset',red,'GuideBold',10.5)
arrow(391,50,391,90,green)
label(341,67,'copy D',green,'GuideBold',10.5)
arrow(139,110,248,110)
label(193,119,'main extension',ink,'GuideRegular',10)
arrow(139,24,248,24)
label(193,33,'auxiliary extension',ink,'GuideRegular',10)
finish()
new('example','Two visits with an intervening extension',118)
for j,(prefix,items,tick) in enumerate([
  ('Before the first visit','an',''),
  ('First visit','anb','b'),
  ('Another requirement','anbd','d'),
  ('Second visit','anbde','e')]):
    y=103-29*j
    c.setFont('GuideRegular',11); c.setFillColor(HexColor(ink)); c.drawString(3,y-3,prefix)
    for i,s in enumerate(items):
        inside=s in 'abe'
        x=150+i*57
        block(x,y-11,51,22, mint if inside else ice)
        label(x+25.5,y-4.5,s,green if inside else ink,'GuideItalic',15)
        if tick==s:
            c.setLineWidth(1.0); c.setStrokeColor(HexColor(green if inside else ink))
            c.roundRect(x,y-11,51,22,4,stroke=1,fill=0)
finish()
