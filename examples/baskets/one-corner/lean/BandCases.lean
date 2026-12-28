import Sweep
namespace BandCases
open Lean.Grind Std Guard Sweep
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def minI (a b : Zed) := min a b
def maxI (a b : Zed) := max a b
def pairI (a b : Zed) : XY Zed := (a,b)
def bothI (a b : Prop) := a ∧ b
def leadI (a b c d e : XY Zed) := lead a b c d e
def sideI (a b : Zed) := a < b

def totalBand (a b : Band) :=
  iv (lo a + lo b) (hi a + hi b)

def fourBand (a b c d : Zed) :=
  iv (minI (minI a b) (minI c d)) (maxI (maxI a b) (maxI c d))

def timesBand (a b : Band) :=
  fourBand (lo a * lo b) (lo a * hi b) (hi a * lo b) (hi a * hi b)

def between3 (p q r : XY Zed) :=
  minusBox (timesBand (boxX q r) (boxY p q)) (timesBand (boxX p q) (boxY q r))

def leftFactor (p q r s : XY Zed) :=
  timesBand (between3 p q r) (boxY q s)

def rightFactor (p q r s : XY Zed) :=
  timesBand (between3 q r s) (boxY p q)

def across (p q r s z : XY Zed) :=
  minusBox (timesBand (leftFactor p q r s) (timesBand (boxY r s) (boxY p z)))
           (timesBand (rightFactor p q r s) (timesBand (boxY p r) (boxY s z)))

def down (p q r s z : XY Zed) :=
  totalBand
    (minusBox
      (minusBox (timesBand (leftFactor p q r s) (timesBand (boxX r s) (boxY p z)))
                (timesBand (rightFactor p q r s) (timesBand (boxX p r) (boxY s z))))
      (timesBand (leftFactor p q r s) (between3 r s z)))
    (timesBand (rightFactor p q r s) (between3 p r z))

def increases (p q r s z : XY Zed) :=
  bothI (sideI 0 (lo (across p q r s z))) (sideI 0 (lo (down p q r s z)))

def positiveT (p q r : XY Zed) :=
  sideI 0 (lo (between3 p q r))

def convex (p q r s t : XY Zed) :=
  bothI (positiveT p r t) (bothI (positiveT q r s) (bothI (positiveT p q r)
   (bothI (positiveT r s t) (bothI (positiveT p q t) (bothI (positiveT p q s)
   (bothI (positiveT p s t) (positiveT q s t)))))))

def posCorner (p : XY Zed) :=
  pairI (zx p + 1) (zy p - 1)

def negCorner (p : XY Zed) :=
  pairI (zx p - 1) (zy p + 1)

def steps (p q r s t : XY Zed) :=
  bothI (increases q r s t p) (bothI (increases p r s t q)
   (bothI (increases p q s t r) (bothI (increases p q r t s) (increases p q r s t))))

def limiting (p q r s t : XY Zed) :=
  leadI (posCorner p) (negCorner q) (posCorner r) (negCorner s) (posCorner t)

def passes (p q r s t : XY Zed) :=
  bothI (convex p q r s t) (bothI (steps p q r s t) (sideI (limiting p q r s t) 0))

theorem add_band {i j : Band} {a b : K} (p : inBand i a) (q : inBand j b) :
    inBand (totalBand i j) (a+b) := by
  simp only [inBand,totalBand,iv,lo,hi,Ring.intCast_add] at p q ⊢
  grind

private theorem cast_le_int (a b : Int) (h : a≤b) : (a:K)≤(b:K) := by
  have m := OrderedRing.nonneg_intCast_of_nonneg (R:=K) _ (Int.sub_nonneg_of_le h)
  rw [Ring.intCast_sub] at m;grind

theorem bounds_law (a b c d : Zed) :
    inBand (fourBand a b c d) (a:K) ∧ inBand (fourBand a b c d) (b:K) ∧
    inBand (fourBand a b c d) (c:K) ∧ inBand (fourBand a b c d) (d:K) := by
  simp only [inBand,fourBand,iv,lo,hi,minI,maxI]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals apply cast_le_int; omega

theorem interpolate_law (i j : Band) (a b : K) (p : inBand i a)
    (l : inBand j ((lo i:K)*b)) (r : inBand j ((hi i:K)*b)) : inBand j (a*b) := by
  by_cases h : 0 ≤ b
  · have u := OrderedRing.mul_le_mul_of_nonneg_right p.1 h
    have v := OrderedRing.mul_le_mul_of_nonneg_right p.2 h
    unfold inBand at *;grind
  · have n : 0≤ -b := by grind
    have u := OrderedRing.mul_le_mul_of_nonneg_right p.1 n
    have v := OrderedRing.mul_le_mul_of_nonneg_right p.2 n
    unfold inBand at *;grind

theorem signed_band {i j : Band} {a b : K} (p : inBand i a) (q : inBand j b) :
    inBand (timesBand i j) (a*b) := by
  have h := bounds_law (K:=K) (lo i * lo j) (lo i * hi j) (hi i * lo j) (hi i * hi j)
  change inBand (timesBand i j) _ ∧ inBand (timesBand i j) _ ∧
    inBand (timesBand i j) _ ∧ inBand (timesBand i j) _ at h
  simp only [Ring.intCast_mul] at h
  obtain ⟨ll,lr,rl,rr⟩ := h
  apply interpolate_law _ _ _ _ p
  · rw [Lean.Grind.CommSemiring.mul_comm]
    apply interpolate_law _ _ _ _ q
    · rw [Lean.Grind.CommSemiring.mul_comm];exact ll
    · rw [Lean.Grind.CommSemiring.mul_comm];exact lr
  · rw [Lean.Grind.CommSemiring.mul_comm]
    apply interpolate_law _ _ _ _ q
    · rw [Lean.Grind.CommSemiring.mul_comm];exact rl
    · rw [Lean.Grind.CommSemiring.mul_comm];exact rr

theorem tri_band {p q r : XY Zed} {a b c : XY K} (ha : inside p a) (hb : inside q b) (hc : inside r c) :
    inBand (between3 p q r) (turn a b c) :=
  subtract_band (signed_band (x_band hb hc) (y_band ha hb))
                (signed_band (x_band ha hb) (y_band hb hc))

theorem slope_law {p q r s z : XY Zed} {a b c d w t : XY K} (ok : increases p q r s z)
    (ha : inside p a) (hb : inside q b) (hc : inside r c) (hd : inside s d)
    (hw : inside z w) (ht : inside z t) :
    0 < riseX a b c d t ∧ 0 < riseY a b c d w t := by
  have f := signed_band (tri_band ha hb hc) (y_band hb hd)
  have g := signed_band (tri_band hb hc hd) (y_band ha hb)
  exact ⟨positive_band (subtract_band (signed_band f (signed_band (y_band hc hd) (y_band ha ht)))
        (signed_band g (signed_band (y_band ha hc) (y_band hd ht)))) ok.1,
    positive_band (add_band (subtract_band (subtract_band
        (signed_band f (signed_band (x_band hc hd) (y_band ha ht)))
        (signed_band g (signed_band (x_band ha hc) (y_band hd ht))))
        (signed_band f (tri_band hc hd hw)))
        (signed_band g (tri_band ha hc hw))) ok.2⟩

theorem push_law {p q r s z : XY Zed} {a b c d w t : XY K} (ok : increases p q r s z)
    (ha : inside p a) (hb : inside q b) (hc : inside r c) (hd : inside s d)
    (hw : inside z w) (ht : inside z t) (hx : x w ≤ x t) (hy : y t ≤ y w) :
    lead a b c d w ≤ lead a b c d t := by
  obtain ⟨u,v⟩ := slope_law ok ha hb hc hd hw ht
  have m := OrderedRing.mul_le_mul_of_nonneg_right (show 0≤dx w t by unfold dx;grind)
    (show 0≤riseX a b c d t by grind)
  have n := OrderedRing.mul_le_mul_of_nonneg_right (show dy w t≤0 by unfold dy;grind)
    (show 0≤riseY a b c d w t by grind)
  have e := increment_law a b c d w t
  grind

def image (p : XY Zed) : XY K := ((zx p:K),(zy p:K))

theorem corners_law {p : XY Zed} {w : XY K} (h : inside p w) :
    inside p (image (posCorner p) : XY K) ∧ inside p (image (negCorner p) : XY K) ∧
    x w ≤ x (image (posCorner p)) ∧ y (image (posCorner p)) ≤ y w ∧
    x (image (negCorner p)) ≤ x w ∧ y w ≤ y (image (negCorner p)) := by
  simp only [inside,inBand,unitBox,iv,lo,hi,posCorner,negCorner,image,pairI,zx,zy,x,y,
    addI,subI,unitI,Ring.intCast_sub,Ring.intCast_add] at *
  have pos : (0:K)<((1:Int):K) := OrderedRing.pos_intCast_of_pos _ (by decide)
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem order_law (p q r s t : XY K) : lead p q r s t = -lead p r s t q ∧
    lead p q r s t = lead p q s t r := by
  rw [←minor_law,←minor_law,←minor_law]
  simp only [minor,triple]
  constructor <;> grind

theorem summit_law {p q r s t : XY Zed} {a b c d e : XY K}
    (cert : steps p q r s t) (ha : inside p a) (hb : inside q b)
    (hc : inside r c) (hd : inside s d) (he : inside t e) :
    lead a b c d e ≤ (limiting p q r s t:K) := by
  obtain ⟨f,g,h,i,j⟩ := cert
  obtain ⟨na,_,xa,ya,_⟩ := corners_law ha
  obtain ⟨_,nb,_,_,xb,yb⟩ := corners_law hb
  obtain ⟨nc,_,xc,yc,_⟩ := corners_law hc
  obtain ⟨_,nd,_,_,xd,yd⟩ := corners_law hd
  obtain ⟨ne,_,xe,ye,_⟩ := corners_law he
  have m1 := push_law f hb hc hd he ha na xa ya
  have m2 := push_law g na hc hd he nb hb xb yb
  have m3 := push_law h na nb hd he hc nc xc yc
  have m4 := push_law i na nb nc he nd hd xd yd
  have m5 := push_law j na nb nc nd he ne xe ye
  let a0 := image (K:=K) (posCorner p)
  let b0 := image (K:=K) (negCorner q)
  let c0 := image (K:=K) (posCorner r)
  let d0 := image (K:=K) (negCorner s)
  let e0 := image (K:=K) (posCorner t)
  have u : lead a b c d e ≤ lead a0 b c d e := by
    rw [rotate_law a,rotate_law a0];exact m1
  have v : lead a0 b c d e ≤ lead a0 b0 c d e := by
    rw [(order_law a0 b c d e).1,(order_law a0 b0 c d e).1];unfold b0 a0; grind
  have w : lead a0 b0 c d e ≤ lead a0 b0 c0 d e := by
    rw [(order_law a0 b0 c d e).2,(order_law a0 b0 c0 d e).2]; exact m3
  have y : lead a0 b0 c0 d e ≤ lead a0 b0 c0 d0 e := by
    rw [switch_law a0 b0 c0 d e,switch_law a0 b0 c0 d0 e];unfold a0 b0 c0 d0;grind
  have z : lead a0 b0 c0 d0 e ≤ lead a0 b0 c0 d0 e0 := m5
  have cast : lead a0 b0 c0 d0 e0 = (limiting p q r s t:K) := by
    simp only [limiting,leadI,lead,firstW,secondW,turn,dx,dy,a0,b0,c0,d0,e0,image,x,Guard.y,zx,zy,
      Ring.intCast_sub,Ring.intCast_mul]
  grind

theorem box_law {p q r s t : XY Zed} {a b c d e : XY K}
    (cert : passes p q r s t) (ha : inside p a) (hb : inside q b)
    (hc : inside r c) (hd : inside s d) (he : inside t e) :
    Certified a b c d e := by
  obtain ⟨⟨s1,s2,s3,s4,s5,s6,s7,s8⟩,cert0,v⟩ := cert
  apply Sweep.signs_law
  · exact ⟨positive_band (tri_band ha hc he) s1, positive_band (tri_band hb hc hd) s2,
      positive_band (tri_band ha hb hc) s3, positive_band (tri_band hc hd he) s4,
      positive_band (tri_band ha hb he) s5, positive_band (tri_band ha hb hd) s6,
      positive_band (tri_band ha hd he) s7, positive_band (tri_band hb hd he) s8⟩
  · have neg : (0:K) < ((0 - limiting p q r s t:Int):K) :=
      OrderedRing.pos_intCast_of_pos _ (Int.sub_pos_of_lt v)
    rw [Ring.intCast_sub] at neg
    have k := summit_law cert0 ha hb hc hd he
    grind
end BandCases
