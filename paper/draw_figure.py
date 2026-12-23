"""Reproduce the vector illustration used in the manuscript (ReportLab)."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as color
from math import atan2, sin, cos

out = Path(__file__).with_name("reset-copy.pdf")
c = Canvas(str(out), pagesize=(430, 110), invariant=1)
c.setTitle("Transferring a block over a reset")
c.setAuthor("")
ink, accent, muted = "#18314B", "#086859", "#536574"

def label(x, y, txt, size=10, font="Helvetica", tint=ink):
    c.setFillColor(color(tint))
    c.setFont(font, size)
    c.drawCentredString(x, y, txt)

def arrow(x, y, u, v, tint=muted):
    c.setLineWidth(.84)
    c.setStrokeColor(color(tint))
    c.line(x, y, u, v)
    a = atan2(v-y,u-x)
    for b in [a+.48, a-.48]:
        c.line(u, v, u-4.5*cos(b), v-4.5*sin(b))

def tile(x, y, title, fg, bg, w=48):
    c.setFillColor(color(bg))
    c.roundRect(x, y-12, w, 24, 2.5, stroke=0, fill=1)
    label(x+w/2, y-3.5, title, 10, "Helvetica-Bold", fg)

def state(x, y, name, private=True, block=False):
    label(x+9, y-4, name, 15, "Times-Italic")
    tile(x+25, y, "C", ink, "#DFEAF5")
    if private:
        tile(x+76, y, "E", ink, "#DFEAF5")
    else:
        tile(x+76, y, "E out", "#943C2B", "#F9E8DF")
    if block:
        tile(x+127, y, "D", accent, "#D9F0E8")

state(2, 90, "q")
state(2, 20, "r", private=False)
state(251, 20, "t", private=False, block=True)
state(251, 90, "u", block=True)
arrow(79, 73, 79, 37)
label(47, 52, "reset", 10, tint=muted)
arrow(376, 37, 376, 73, accent)
label(333, 52, "copy D", 10, tint=accent)
arrow(138, 90, 241, 90)
label(190, 96, "extend q", 9.5, tint=muted)
arrow(138, 20, 241, 20)
label(190, 26, "extend r", 9.5, tint=muted)
c.showPage()
c.save()
