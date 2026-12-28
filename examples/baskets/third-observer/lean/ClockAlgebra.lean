namespace ClockAlgebra
open Lean.Grind
variable {K : Type} [CommRing K]
abbrev Quad (K : Type) := K × K × K
def mkQ (a b c : K) : Quad K := (a,b,c)
def qa (p : Quad K) := p.1
def qb (p : Quad K) := p.2.1
def qc (p : Quad K) := p.2.2

def val (p : Quad K) (t : K) :=
  qa p + qb p*t + qc p*t*t

def p1 (a b t : K) :=
  a + b*t

def p2 (a b c t : K) :=
  a + t*p1 b c t

def p3 (a b c d t : K) :=
  a + t*p2 b c d t

def p4 (a b c d e t : K) :=
  a + t*p3 b c d e t

def m0 (p q : Quad K) :=
  qa p*qa q

def m1 (p q : Quad K) :=
  qa p*qb q + qb p*qa q

def m2 (p q : Quad K) :=
  qa p*qc q + qb p*qb q + qc p*qa q

def m3 (p q : Quad K) :=
  qb p*qc q + qc p*qb q

def m4 (p q : Quad K) :=
  qc p*qc q

def mix (a b : K) (p q : Quad K) :=
  mkQ (a*qa p-b*qa q) (a*qb p-b*qb q) (a*qc p-b*qc q)

theorem first_law (a b s t : K) :
    p1 a b t - p1 a b s = (t-s)*b := by
  simp only [p1]
  grind

theorem second_law (a b c s t : K) :
    p2 a b c t - p2 a b c s = (t-s)*p1 (p1 b c s) c t := by
  simp only [p2,p1]
  grind

theorem third_law (a b c d s t : K) :
    p3 a b c d t - p3 a b c d s = (t-s)*p2 (p2 b c d s) (p1 c d s) d t := by
  simp only [p3,p2,p1]
  grind

theorem fourth_law (a b c d e s t : K) :
    p4 a b c d e t - p4 a b c d e s = (t-s)*p3 (p3 b c d e s) (p2 c d e s) (p1 d e s) e t := by
  simp only [p4,p3,p2,p1]
  grind

theorem products_law (p q r s : Quad K) (t : K) :
    val p t*val q t - val r t*val s t =
      p4 (m0 p q-m0 r s) (m1 p q-m1 r s) (m2 p q-m2 r s) (m3 p q-m3 r s) (m4 p q-m4 r s) t := by
  simp only [val,m0,m1,m2,m3,m4,p4,p3,p2,p1]
  grind

theorem mix_law (a b : K) (p q : Quad K) (t : K) :
    val (mix a b p q) t = a*val p t - b*val q t := by
  simp only [val,mix,mkQ,qa,qb,qc]
  grind
end ClockAlgebra
