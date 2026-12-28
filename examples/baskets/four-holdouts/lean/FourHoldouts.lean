import GridDuel
namespace FourHoldouts
open Lean.Grind Std Guard Reports Precision TwoDials OneEllipse GridDuel
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def form (a b c d e f x y z : K) :=
  (a*x+b*y+d*z)*x+(c*y+e*z)*y+f*z*z

def slopeX (a b d x y z w : K) :=
  (a+a)*x+b*(y+w)+d*z

def slopeY (b c e x y z : K) :=
  (c+c)*y+b*x+e*z

def remainderQ (a b c u v w : K) :=
  a*u*u + c*v*v + b*u*(w-v)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem expand_law (a b c d e f x y z w u v : K) :
    form a b c d e f (x-u) (y+v) z = form a b c d e f x y z -
      slopeX a b d x y z w * u + slopeY b c e x y z * v + remainderQ a b c u v w := by
  unfold form slopeX slopeY remainderQ
  grind

theorem rectangle_law (a b c d e f x y z w u v : K)
    (ha : a≤0) (hb : b≤0) (hc : c≤0) (hu : 0≤u) (hv : 0≤v) (hw : v≤w)
    (origin : form a b c d e f x y z < 0)
    (sx : 0 < slopeX a b d x y z w) (sy : slopeY b c e x y z < 0) :
    form a b c d e f (x-u) (y+v) z < 0 := by
  have small {a b : K} (neg : a≤0) (pos : 0≤b) : a*b≤0 := by
    have r := OrderedRing.mul_le_mul_of_nonneg_right neg pos;grind
  have m1 := small (small ha hu) hu
  have m2 := small (small hc hv) hv
  have m3 := small (small hb hu) (show 0≤w-v by grind)
  have m4 := small (show -(slopeX a b d x y z w) ≤ 0 by grind) hu
  have m5 := small (show slopeY b c e x y z ≤ 0 by grind) hv
  rw [expand_law _ _ _ _ _ _ _ _ _ w]
  unfold remainderQ
  grind

private theorem neg_cast (z : Int) (h : z<0) : (z:K)<0 := by
  have p : (0:K)<((0-z:Int):K) := OrderedRing.pos_intCast_of_pos _ (Int.sub_pos_of_lt h)
  rw [Ring.intCast_sub] at p
  grind

def firstAt (i : Zed) (u v : K) :=
  form (ovalA:K) (ovalB:K) (ovalC:K) (ovalD:K) (ovalE:K) (ovalF:K)
    ((highX i:K)-u) ((lowY i:K)+v) (denom:K)

theorem exclusion_law (i : Zed) (h : i ∈ miss) (u v : K)
    (hu : 0≤u) (hv : 0≤v) (hw : v≤((2:Int):K)) :
    firstAt i u v < 0 := by
  obtain ⟨e,hx,hy⟩ := bound_spec i h
  have ce := neg_cast (K:=K) _ e
  have cx : (0:K)<(lowerGX i:K) := OrderedRing.pos_intCast_of_pos _ hx
  have cy := neg_cast (K:=K) _ hy
  have ha := neg_cast (K:=K) ovalA (by decide)
  have hb := neg_cast (K:=K) ovalB (by decide)
  have hc := neg_cast (K:=K) ovalC (by decide)
  apply rectangle_law _ _ _ _ _ _ _ _ _ _ _ _ (by grind) (by grind) (by grind) hu hv hw
  · simp only [gold,hom,Ring.intCast_add,Ring.intCast_mul] at ce
    exact ce
  · simp only [lowerGX,Ring.intCast_add,Ring.intCast_mul] at cx
    unfold slopeX
    grind
  · simp only [upperGY,Ring.intCast_add,Ring.intCast_mul] at cy
    unfold slopeY
    grind

def Clock (s : Ticks) := Anchors s ∧ ∀ i ∈ s, i ∈ grid

theorem full_grid_law : Clock grid := ⟨layout_law.2.2.2,fun _ h => h⟩

def Verdict (K : Type) [CommRing K] [LE K] [LT K] (s : Ticks) (n : Nat) :=
   (n<12 ∧ Opposite ∧ newProper ∧ ∀ i ∈ s, aligned i ∧ later (tenPow n) i) ∨
   (12≤n ∧ ∃ k, n=12+k ∧ tenPow n=trillion*tenPow k ∧
    ∀ a b c d e f : K, Nonzero a b c d e f → Allowed s (tenPow k) a b c d e f → Proper a b c d e f)

theorem precision_law (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [OrderedRing K] (s : Ticks) (p : Clock s) (n : Nat) : Verdict K s n := by
  by_cases hn : n<12
  · obtain ⟨h,j,k⟩ := duel_law n hn
    exact Or.inl ⟨hn,h,j,fun i hi => k i (p.2 i hi)⟩
  · have e : n=12+(n-12) := by omega
    exact Or.inr ⟨by omega,n-12,e,by rw [← (decimal_law (n-12)).2, ← e],
      forces_law s p.1 (n-12)⟩
end FourHoldouts
