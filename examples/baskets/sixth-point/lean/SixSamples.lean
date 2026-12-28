namespace SixSamples
open Lean.Grind
variable {K : Type} [CommRing K]

abbrev Pt (K : Type) := K × K
def x (p : Pt K) := p.1
def y (p : Pt K) := p.2
def pt (a b : K) : Pt K := (a,b)
structure Poly (K : Type) where
  xx : K
  xy : K
  yy : K
  lx : K
  ly : K
  cc : K
open Poly
def poly (a b c d e f : K) := Poly.mk a b c d e f
def two : K := 1+1

def atP (q : Poly K) (p : Pt K) :=
  xx q*x p*x p + xy q*x p*y p + yy q*y p*y p + lx q*x p + ly q*y p + cc q

def xp (p : Pt K) (h : K) :=
  pt (x p+h) (y p)

def xm (p : Pt K) (h : K) :=
  pt (x p-h) (y p)

def yp (p : Pt K) (h : K) :=
  pt (x p) (y p+h)

def ym (p : Pt K) (h : K) :=
  pt (x p) (y p-h)

def diag (p : Pt K) (h : K) :=
  pt (x p+h) (y p+h)

def ax (q : Poly K) (p : Pt K) :=
  two*xx q*x p + xy q*y p + lx q

def ay (q : Poly K) (p : Pt K) :=
  two*yy q*y p + xy q*x p + ly q

def update (q r : Poly K) (u : K) :=
  poly (xx q+u*xx r) (xy q+u*xy r) (yy q+u*yy r)
       (lx q+u*lx r) (ly q+u*ly r) (cc q+u*cc r)

def lines (a b c d e f : K) :=
  poly (a*d) (a*e+b*d) (b*e) (a*f+c*d) (b*f+c*e) (c*f)

def linear (a b c : K) (p : Pt K) :=
  a*x p+b*y p+c

theorem xx_law (q : Poly K) (p : Pt K) (h : K) :
    atP q (xp p h)+atP q (xm p h)-two*atP q p = two*h*h*xx q := by
  simp only [atP,xp,xm,two,pt,x,y]
  grind

theorem yy_law (q : Poly K) (p : Pt K) (h : K) :
    atP q (yp p h)+atP q (ym p h)-two*atP q p = two*h*h*yy q := by
  simp only [atP,yp,ym,two,pt,x,y]
  grind

theorem xy_law (q : Poly K) (p : Pt K) (h : K) :
    atP q (diag p h)-atP q (xp p h)-atP q (yp p h)+atP q p = h*h*xy q := by
  simp only [atP,diag,xp,yp,pt,x,y]
  grind

theorem lx_law (q : Poly K) (p : Pt K) (h : K) :
    atP q (xp p h)-atP q (xm p h) = two*h*ax q p := by
  simp only [atP,xp,xm,ax,two,pt,x,y]
  grind

theorem ly_law (q : Poly K) (p : Pt K) (h : K) :
    atP q (yp p h)-atP q (ym p h) = two*h*ay q p := by
  simp only [atP,yp,ym,ay,two,pt,x,y]
  grind

theorem update_law (q r : Poly K) (u : K) (p : Pt K) :
    atP (update q r u) p = atP q p + u*atP r p := by
  simp only [atP,update,poly]
  grind

theorem lines_law (a b c d e f : K) (p : Pt K) :
    atP (lines a b c d e f) p = linear a b c p * linear d e f p := by
  simp only [atP,lines,poly,linear]
  grind
end SixSamples
