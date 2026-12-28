import PairStrips
namespace PairVertex
open PairStrips
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def factorX (c : Curve) (x t y z : Num) :=
  aa c*(t+x)+bb c*y+dd c*z

theorem scale_law (c : Curve) (x y z m : Int) :
    value c (m*x) (m*y) (m*z) = m*m*value c x y z := by
  unfold value;grind

theorem blend_law (c : Curve) (x y u v z s t : Int) :
    value c (s*x+t*u) (s*y+t*v) ((s+t)*z) =
      s*s*value c x y z + t*t*value c u v z + s*t*polar c x y u v z := by
  unfold value polar;grind

theorem interpolate_law (c : Curve) (k l h a m b j v : Int) :
    let x := leftX a m b l + j
    let u := leftX a m b h + j
    let z := 2*k*m
    (h-l)*(h-l)*value c (leftX a m b v + j) (rowY m v) z =
       (h-v)*(h-v)*value c x (rowY m l) z + (v-l)*(v-l)*value c u (rowY m h) z +
       (h-v)*(v-l)*polar c x (rowY m l) u (rowY m h) z := by
  intro x u z
  rw [←scale_law,←blend_law]
  have e : (h-l)*(leftX a m b v+j) = (h-v)*x+(v-l)*u := by
    unfold x u leftX;grind
  have f : (h-l)*rowY m v = (h-v)*rowY m l+(v-l)*rowY m h := by
    unfold rowY;grind
  rw [e,f,show h-v+(v-l)=h-l by omega]

theorem same_sign_law (a b c d r t : Int) (hr : 0≤r) (ht : 0≤t) (h : 0<r+t)
    (e : (r+t)*(r+t)*d = r*r*a+t*t*b+r*t*c) (pa : 0<a) (pb : 0<b) (pc : 0<c) : 0<d := by
  have ma := Int.mul_nonneg (Int.mul_nonneg hr hr) (Int.le_of_lt pa)
  have mb := Int.mul_nonneg (Int.mul_nonneg ht ht) (Int.le_of_lt pb)
  have mc := Int.mul_nonneg (Int.mul_nonneg hr ht) (Int.le_of_lt pc)
  have z : 0 < (r+t)*(r+t)*d := by
    rw [e]
    by_cases g : 0<r
    · have y := Int.mul_pos (Int.mul_pos g g) pa; omega
    · have y : 0<t := by omega
      have w := Int.mul_pos (Int.mul_pos y y) pb; omega
  exact Int.pos_of_mul_pos_right z (Int.mul_pos h h)

private theorem splitB {x y : Bool} (v : bothB x y = true) : x=true ∧ y=true := by
  cases x <;> cases y <;> simp [bothB] at *

private theorem lt_of {a b : Num} (v : ltN a b = true) : a<b := of_decide_eq_true v
private theorem le_of {a b : Num} (v : leN a b = true) : a≤b := of_decide_eq_true v

theorem line_law (c : Curve) (k l h a m b v : Int)
    (cert : straddles c (leftX a m b l) (rowY m l) (leftX a m b h) (rowY m h) (2*k*m) = true)
    (hl : l≤v) (hh : v≤h) (pos : l<h) :
    value c (leftX a m b v) (rowY m v) (2*k*m) < 0 ∧
    0 < value c (leftX a m b v+2) (rowY m v) (2*k*m) := by
  have u := (splitB cert).1
  have w := (splitB cert).2
  have p := lt_of (splitB u).1
  have q := lt_of (splitB (splitB u).2).1
  have r := lt_of (splitB (splitB u).2).2
  constructor
  · have e := interpolate_law c k l h a m b 0 v
    simp only [Int.add_zero] at e
    have g := same_sign_law _ _ _ (-value c (leftX a m b v) (rowY m v) (2*k*m)) (h-v) (v-l) (by omega) (by omega) (by omega)
      (by rw [show h-v+(v-l)=h-l by omega];simp only [Int.mul_neg];omega)
      (show 0 < -_ from Int.neg_pos_of_neg p) (Int.neg_pos_of_neg q) (Int.neg_pos_of_neg r)
    exact Int.neg_of_neg_pos g
  · exact same_sign_law _ _ _ _ (h-v) (v-l) (by omega) (by omega) (by omega)
      (by rw [show h-v+(v-l)=h-l by omega];exact interpolate_law c k l h a m b 2 v)
      (lt_of (splitB w).1) (lt_of (splitB (splitB w).2).1) (lt_of (splitB (splitB w).2).2)

theorem order_law (c : Curve) (kind : c=original ∨ c=rival)
    (x t y z : Int) (hx : 838*z≤x) (mid : x≤t) (ht : t≤852*z)
    (_hy : (-89)*z≤y) (hu : y≤(-84)*z) (hz : 0<z) :
    value c x y z ≤ value c t y z := by
  have delta : value c t y z-value c x y z = (t-x)*factorX c x t y z := by
    unfold value factorX;grind
  have g : 0≤factorX c x t y z := by
    rcases kind with rfl|rfl <;>
      simp only [factorX,original,rival,aa,bb,dd,conic] <;> grind
  have p := Int.mul_nonneg (show 0≤t-x by omega) g
  exact Int.sub_nonneg.mp (delta.symm ▸ p)

theorem strip_law (k l h a m b u v : Int) (hk : 0<k) (hl : l≤v) (hh : v≤h)
    (scope : onGrid k u v) (test : strip k l h a m b = true) : aligned k u v := by
  have pos := lt_of (splitB test).1
  have rest := (splitB test).2
  have p := lt_of (splitB rest).1
  have rt := (splitB rest).2
  have aa0 := lt_of (splitB rt).1
  have rt1 := (splitB rt).2
  have xlo := le_of (splitB rt1).1
  have rt2 := (splitB rt1).2
  have xhi := le_of (splitB rt2).1
  have checks := (splitB rt2).2
  have hs := line_law original k l h a m b v (splitB checks).1 hl hh pos
  have es := line_law rival k l h a m b v (splitB checks).2 hl hh pos
  let z := 2*k*m
  let x := m*(2*u+1)
  let y := rowY m v
  let f := leftX a m b v
  have p0 := Int.le_of_lt p
  have ss : 0<z := Int.mul_pos (by omega) p
  have bl : 838*z≤f := by
    have d := Int.mul_le_mul_of_nonneg_left hl (Int.le_of_lt aa0)
    simp only [f,z,leftX] at xlo xhi ⊢;grind
  have bu : f+2≤852*z := by
    have d := Int.mul_le_mul_of_nonneg_left hh (Int.le_of_lt aa0)
    simp only [f,z,leftX] at xlo xhi ⊢;grind
  obtain ⟨i1,i2,i3,i4⟩ := scope
  have xl : 838*z≤x := by
    have t := Int.mul_le_mul_of_nonneg_left i1 p0
    unfold z x;grind
  have xh : x≤852*z := by
    have t := Int.mul_le_mul_of_nonneg_left i2 p0
    unfold z x;grind
  have yl : (-89)*z≤y := by
    have t := Int.mul_le_mul_of_nonneg_left i3 p0
    unfold z y rowY;grind
  have yh : y≤(-84)*z := by
    have t := Int.mul_le_mul_of_nonneg_left i4 p0
    unfold z y rowY;grind
  have scale (c : Curve) : value c x y z = m*m*value c (2*u+1) (2*v+1) (2*k) := by
    unfold z x y rowY
    rw [Int.mul_comm (2*k) m,scale_law]
  have mp : 0<m*m := Int.mul_pos p p
  by_cases side : m*u ≤ a*v+b
  · have e : x≤f := by unfold x f leftX;grind
    have less (c : Curve) (kind : c=original ∨ c=rival) (atLine : value c f y z < 0) :
        value c (2*u+1) (2*v+1) (2*k)<0 := by
      have neg := Int.lt_of_le_of_lt (order_law c kind x f y z xl e (by grind) yl yh ss) atLine
      rw [scale] at neg
      exact Int.neg_of_mul_neg_right neg mp
    exact Or.inl ⟨less original (.inl rfl) hs.1, less rival (.inr rfl) es.1⟩
  · have w : a*v+b+1≤m*u := by omega
    have e : f+2≤x := by unfold x f leftX;grind
    have more (c : Curve) (kind : c=original ∨ c=rival) (atLine : 0<value c (f+2) y z) :
        0<value c (2*u+1) (2*v+1) (2*k) := by
      have good := Int.lt_of_lt_of_le atLine (order_law c kind (f+2) x y z (by grind) e xh yl yh ss)
      rw [scale] at good
      exact Int.pos_of_mul_pos_right good mp
    exact Or.inr ⟨more original (.inl rfl) hs.2,more rival (.inr rfl) es.2⟩

theorem tree_law (k l h u v : Int) (hk : 0<k) (hl : l≤v) (hh : v≤h)
    (scope : onGrid k u v) (t : Cover) (valid : check k l h t = true) : aligned k u v := by
  induction t generalizing l h with
  | leaf a m b => exact strip_law _ _ _ _ _ _ _ _ hk hl hh scope valid
  | join j a b left right =>
    by_cases lo : v≤j
    · exact left l j hl lo (splitB valid).1
    · exact right (j+1) h (by omega) hh (splitB valid).2
end PairVertex
