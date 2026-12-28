import Tilt

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def dxBand (a b : Zed) :=
  bothI (sideI (a-2) b) (sideI b (a+2))

def visits (p q : XY Zed) :=
  bothI (dxBand (zx p) (zx q)) (dxBand (zy p) (zy q))

def low (p u : XY Zed) (a : XY K) :=
  inside p a ∧ x a ≤ x (image (K:=K) u) ∧ y (image (K:=K) u) ≤ y a
def high (p u : XY Zed) (a : XY K) :=
  inside p a ∧ x (image (K:=K) u) ≤ x a ∧ y a ≤ y (image (K:=K) u)

private theorem ordered (a b : Int) (h : a≤b) : (a:K)≤(b:K) := by
  have s := OrderedRing.nonneg_intCast_of_nonneg (R:=K) _ (Int.sub_nonneg_of_le h)
  rw [Ring.intCast_sub] at s;grind

theorem at_site {p u : XY Zed} (h : visits p u) :
    inside p (image (K:=K) u) := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
  unfold sideI at h1 h2 h3 h4
  simp only [inside,inBand,unitBox,iv,lo,hi,subI,addI,unitI,x,y,image]
  exact ⟨⟨ordered _ _ (by grind),ordered _ _ (by grind)⟩,ordered _ _ (by grind),ordered _ _ (by grind)⟩

theorem triangle {p q r : XY Zed} {a b c : XY K} (h : positiveT p q r)
    (ha : inside p a) (hb : inside q b) (hc : inside r c) :
    0 < turn (shift a) (shift b) (shift c) := by
  rw [tilt_area]
  exact OrderedRing.mul_pos (by grind) (positive_band (tri_band ha hb hc) h)

theorem frame {p q r s t : XY Zed} {a b c d e : XY K} (g : convex p q r s t)
    (ha : inside p a) (hb : inside q b) (hc : inside r c) (hd : inside s d) (he : inside t e) :
    Turns (shift a) (shift b) (shift c) (shift d) (shift e) := by
  obtain ⟨f,h,i,j,k,l,m,n⟩ := g
  exact ⟨triangle f ha hc he,triangle h hb hc hd,triangle i ha hb hc,triangle j hc hd he,
    triangle k ha hb he,triangle l ha hb hd,triangle m ha hd he,triangle n hb hd he⟩

theorem cap {p q r s t : XY Zed} {u v w m n : XY Zed} {a b c d e : XY K}
    (ok : steady p q r s t)
    (au : visits p u) (bv : visits q v) (cw : visits r w) (dm : visits s m) (en : visits t n)
    (ha : low p u a) (hb : high q v b) (hc : low r w c) (hd : high s m d) (he : low t n e) :
    lead (shift a) (shift b) (shift c) (shift d) (shift e) ≤
      lead (shift (image u)) (shift (image v)) (shift (image w)) (shift (image m)) (shift (image n)) := by
  obtain ⟨_,f,g,h,i,j⟩ := ok
  have h1 := push f hb.1 hc.1 hd.1 he.1 ha.1 (at_site au) ha.2.1 ha.2.2
  have h2 := push g (at_site au) hc.1 hd.1 he.1 (at_site bv) hb.1 hb.2.1 hb.2.2
  have h3 := push h (at_site au) (at_site bv) hd.1 he.1 hc.1 (at_site cw) hc.2.1 hc.2.2
  have h4 := push i (at_site au) (at_site bv) (at_site cw) he.1 (at_site dm) hd.1 hd.2.1 hd.2.2
  have h5 := push j (at_site au) (at_site bv) (at_site cw) (at_site dm) he.1 (at_site en) he.2.1 he.2.2
  let A := shift (image (K:=K) u)
  let B := shift (image (K:=K) v)
  let C := shift (image (K:=K) w)
  let D := shift (image (K:=K) m)
  have r1 : lead (shift a) (shift b) (shift c) (shift d) (shift e) ≤ lead A (shift b) (shift c) (shift d) (shift e) := by
    rw [rotate_law (shift a),rotate_law A];exact h1
  have r2 : lead A (shift b) (shift c) (shift d) (shift e) ≤ lead A B (shift c) (shift d) (shift e) := by
    rw [(order_law A (shift b) _ _ _).1,(order_law A B _ _ _).1];unfold B A;grind
  have r3 : lead A B (shift c) (shift d) (shift e) ≤ lead A B C (shift d) (shift e) := by
    rw [(order_law A B (shift c) _ _).2,(order_law A B C _ _).2];exact h3
  have r4 : lead A B C (shift d) (shift e) ≤ lead A B C D (shift e) := by
    rw [switch_law A B C (shift d),switch_law A B C D];unfold D C B A;grind
  exact le_trans r1 (le_trans r2 (le_trans r3 (le_trans r4 h5)))

end LastDigit
