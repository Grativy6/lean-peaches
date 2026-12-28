import BandCases

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def tiltY (p q : XY Zed) :=
  totalBand (boxX p q) (timesBand (iv 20 20) (boxY p q))

def tiltT (p q r : XY Zed) :=
  timesBand (iv 20 20) (between3 p q r)

def facF (p q r s : XY Zed) :=
  timesBand (tiltT p q r) (tiltY q s)

def facB (p q r s : XY Zed) :=
  timesBand (tiltT q r s) (tiltY p q)

def riseU (p q r s z : XY Zed) :=
  minusBox (timesBand (facF p q r s) (timesBand (tiltY r s) (tiltY p z)))
           (timesBand (facB p q r s) (timesBand (tiltY p r) (tiltY s z)))

def riseV (p q r s z : XY Zed) :=
  totalBand
    (minusBox
     (minusBox (timesBand (facF p q r s) (timesBand (boxX r s) (tiltY p z)))
               (timesBand (facB p q r s) (timesBand (boxX p r) (tiltY s z))))
     (timesBand (facF p q r s) (tiltT r s z)))
    (timesBand (facB p q r s) (tiltT p r z))

def check5 (p q r s z : XY Zed) :=
  bothI (sideI 0 (lo (riseV p q r s z))) (sideI (hi (riseV p q r s z)) (lo (riseU p q r s z)))

def steady (p q r s t : XY Zed) :=
  bothI (convex p q r s t) (bothI (check5 q r s t p) (bothI (check5 p r s t q)
    (bothI (check5 p q s t r) (bothI (check5 p q r t s) (check5 p q r s t)))))

def shiftZ (p : XY Zed) :=
  pairI (zx p) (zx p + 20 * zy p)

def heightZ (p q r s t : XY Zed) :=
  leadI (shiftZ p) (shiftZ q) (shiftZ r) (shiftZ s) (shiftZ t)

def shift (p : XY K) : XY K := (x p,x p + 20 * y p)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem tilt_area (a b c : XY K) :
    turn (shift a) (shift b) (shift c) = 20 * turn a b c := by
  simp only [turn,dx,dy,x,y,shift]
  grind

private theorem twenty : inBand (iv 20 20) (20:K) := by
  change ((20:Int):K) ≤ 20 ∧ (20:K) ≤ ((20:Int):K)
  grind

private theorem lat {p q : XY Zed} {a b : XY K} (ha : inside p a) (hb : inside q b) :
    inBand (tiltY p q) (dy (shift a) (shift b)) := by
  have h := add_band (x_band ha hb) (signed_band twenty (y_band ha hb))
  rw [show dy (shift a) (shift b) = dx a b + 20 * dy a b by simp only [dx,dy,shift,x,y];grind]
  exact h

private theorem area {p q r : XY Zed} {a b c : XY K} (ha : inside p a) (hb : inside q b) (hc : inside r c) :
    inBand (tiltT p q r) (turn (shift a) (shift b) (shift c)) := by
  rw [tilt_area];exact signed_band twenty (tri_band ha hb hc)

theorem gradient {p q r s z : XY Zed} {a b c d w t : XY K} (ok : check5 p q r s z)
    (ha : inside p a) (hb : inside q b) (hc : inside r c) (hd : inside s d)
    (hw : inside z w) (ht : inside z t) :
    0 < riseY (shift a) (shift b) (shift c) (shift d) (shift w) (shift t) ∧
    riseY (shift a) (shift b) (shift c) (shift d) (shift w) (shift t) <
      riseX (shift a) (shift b) (shift c) (shift d) (shift t) := by
  have f := signed_band (area ha hb hc) (lat hb hd)
  have g := signed_band (area hb hc hd) (lat ha hb)
  have u := subtract_band (signed_band f (signed_band (lat hc hd) (lat ha ht)))
        (signed_band g (signed_band (lat ha hc) (lat hd ht)))
  have v := add_band (subtract_band (subtract_band
        (signed_band f (signed_band (x_band hc hd) (lat ha ht)))
        (signed_band g (signed_band (x_band ha hc) (lat hd ht))))
        (signed_band f (area hc hd hw)))
        (signed_band g (area ha hc hw))
  exact ⟨positive_band v ok.1,separate_band v u ok.2⟩

theorem push {p q r s z : XY Zed} {a b c d w t : XY K} (ok : check5 p q r s z)
    (ha : inside p a) (hb : inside q b) (hc : inside r c) (hd : inside s d)
    (hw : inside z w) (ht : inside z t) (hx : x w ≤ x t) (hy : y t ≤ y w) :
    lead (shift a) (shift b) (shift c) (shift d) (shift w) ≤
    lead (shift a) (shift b) (shift c) (shift d) (shift t) := by
  obtain ⟨v,uv⟩ := gradient ok ha hb hc hd hw ht
  have m := OrderedRing.mul_le_mul_of_nonneg_right
    (show dy (shift w) (shift t) ≤ dx (shift w) (shift t) by simp only [dx,dy,shift,x,y] at *;grind)
    (show 0 ≤ riseY (shift a) (shift b) (shift c) (shift d) (shift w) (shift t) by grind)
  have n := OrderedRing.mul_le_mul_of_nonneg_left (le_of_lt uv)
    (show 0 ≤ dx (shift w) (shift t) by simp only [dx,shift,x] at *;grind)
  have e := increment_law (shift a) (shift b) (shift c) (shift d) (shift w) (shift t)
  grind

end LastDigit
