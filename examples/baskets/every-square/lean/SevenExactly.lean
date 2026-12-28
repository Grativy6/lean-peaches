import EverySquare
import OneCorner
import OneEllipse
noncomputable section
namespace SevenExactly
open Strips ArcBox EverySquare DialSets
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192



abbrev Report := Int × Int
def scale (n : Nat) := (10:Int)^n
def Correct (n : Nat) (r : ℝ) (f : Report) :=
  0 ≤ r ∧ r ≤ 1 ∧ InCell (scale n) f.1 f.2 (posX r) (posY r)

def Coordinates (f : Report) (p : Guard.XY ℝ) :=
  Guard.inside (2*f.1,2*f.2) p

def Hits (f : Report) (a b c d e g : ℝ) :=
  ∃ z : Guard.XY ℝ, Coordinates f z ∧ OneEllipse.through a b c d e g z = 0

def OnlyHyperbolas (p q r s t : Report) :=
  ∀ a b c d e g : ℝ, OneEllipse.Nonzero a b c d e g →
    Hits p a b c d e g → Hits q a b c d e g → Hits r a b c d e g →
    Hits s a b c d e g → Hits t a b c d e g → OneEllipse.Proper a b c d e g

def EachChoice (p q r s t : Report) :=
  ∀ a b c d e : Guard.XY ℝ, Coordinates p a → Coordinates q b → Coordinates r c →
    Coordinates s d → Coordinates t e → Guard.Certified a b c d e

def Possible (n : Nat) :=
  ∃ u v w x y : ℝ, ∃ p q r s t : Report,
    u<v ∧ v<w ∧ w<x ∧ x<y ∧
    Correct n u p ∧ Correct n v q ∧ Correct n w r ∧ Correct n x s ∧ Correct n y t ∧
    OnlyHyperbolas p q r s t

def A := embed (aa rival)
def B := embed (bb rival)
def C := embed (cc rival)
def S (n : Nat) : ℝ := 2 * (scale n:ℝ)
def D (n : Nat) := S n*embed (dd rival)
def E (n : Nat) := S n*embed (ee rival)
def F (n : Nat) := S n*S n*embed (ff rival)

theorem counterpart_law (n : Nat) :
    OneEllipse.Nonzero A B C (D n) (E n) (F n) ∧ ¬ OneEllipse.Proper A B C (D n) (E n) (F n) := by
  have ha : A≠0 := by norm_num [A,embed,rival,aa,conic]
  have hd : Guard.deltaQ A B C < 0 := by
    norm_num [Guard.deltaQ,A,B,C,embed,rival,conic,aa,bb,cc]
  exact ⟨fun z => ha z.1,fun g => (not_lt.mpr hd.le) g.1⟩

theorem scale_law (n : Nat) (u v : ℝ) :
    OneEllipse.through A B C (D n) (E n) (F n) (S n*u,S n*v) =
    S n*S n*ArcBox.eval rival u v := by
  simp only [OneEllipse.through,OneEllipse.value,Guard.evalQ,Guard.x,Guard.y,A,B,C,D,E,F,ArcBox.eval]
  ring

theorem rivals_law (n : Nat) (lo : n ≤ 6) (r : ℝ) (q : Report) (ok : Correct n r q) :
    Hits q A B C (D n) (E n) (F n) := by
  obtain ⟨p,hk,w⟩ := ok
  obtain ⟨x,y,⟨xl,xh,yl,yh⟩,eq⟩ := digit_law n lo q.1 q.2 r p hk w
  refine ⟨(S n*x,S n*y),?_,?_⟩
  · simp only [Coordinates,Guard.inside,Guard.inBand,Guard.unitBox,Guard.subI,Guard.addI,Guard.unitI,
      Guard.lo,Guard.hi,Guard.iv,Guard.zx,Guard.zy,Guard.x,Guard.y,S,scale]
    push_cast at *
    exact ⟨⟨xl.le,xh.le⟩,yl.le,yh.le⟩
  · rw [scale_law,eq];ring

theorem lower_law (n : Nat) (lo : n ≤ 6) : ¬ Possible n := by
  rintro ⟨u,v,w,x,y,p,q,r,s,t,_,_,_,_,a1,a2,a3,a4,a5,h⟩
  have k := counterpart_law n
  exact k.2 (h _ _ _ _ _ _ k.1 (rivals_law n lo _ _ a1) (rivals_law n lo _ _ a2)
    (rivals_law n lo _ _ a3) (rivals_law n lo _ _ a4) (rivals_law n lo _ _ a5))

theorem each_law : EachChoice (coarse s70) (coarse s71) (coarse s72) (coarse s73) (coarse s74) :=
  fun _ _ _ _ _ h1 h2 h3 h4 h5 => BandCases.box_law seven_corner.1 h1 h2 h3 h4 h5

theorem positive_law : OnlyHyperbolas (coarse s70) (coarse s71) (coarse s72) (coarse s73) (coarse s74) := by
  intro a b c d e g nz hp hq hr hs ht
  obtain ⟨p,p0,p1⟩ := hp
  obtain ⟨q,q0,q1⟩ := hq
  obtain ⟨r,r0,r1⟩ := hr
  obtain ⟨s,s0,s1⟩ := hs
  obtain ⟨t,t0,t1⟩ := ht
  have cert : Guard.Certified p q r s t := BandCases.box_law seven_corner.1 p0 q0 r0 s0 t0
  exact OneEllipse.anchor_law _ _ _ _ _ _ _ _ _ _ _ cert nz p1 q1 r1 s1 t1

def atTick (s : Stamp) : ℝ := (moment s:ℝ)/(step:ℝ)

theorem calibrated_law :
    Correct 7 (atTick s70) (coarse s70) ∧ Correct 7 (atTick s71) (coarse s71) ∧
    Correct 7 (atTick s72) (coarse s72) ∧ Correct 7 (atTick s73) (coarse s73) ∧
    Correct 7 (atTick s74) (coarse s74) := by
  norm_num [Correct,scale,InCell,atTick,s70,s71,s72,s73,s74,moment,step,mark,coarse,posX,posY,numerX,numerY,denom]

theorem upper_law : Possible 7 := by
  refine ⟨atTick s70,atTick s71,atTick s72,atTick s73,atTick s74,
    coarse s70,coarse s71,coarse s72,coarse s73,coarse s74,?_,?_,?_,?_,calibrated_law.1,
    calibrated_law.2.1,calibrated_law.2.2.1,calibrated_law.2.2.2.1,calibrated_law.2.2.2.2,positive_law⟩
  all_goals norm_num [atTick,s70,s71,s72,s73,s74,mark,moment,step]

theorem minimum_law : Possible 7 ∧
    EachChoice (coarse s70) (coarse s71) (coarse s72) (coarse s73) (coarse s74) ∧
    ∀ n : Nat, Possible n → 7 ≤ n := by
  refine ⟨upper_law,each_law,?_⟩
  intro n h
  by_contra lo
  exact lower_law n (by omega) h
end SevenExactly
