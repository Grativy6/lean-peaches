import TestZero
noncomputable section
namespace Window.Witness
open Polynomial Window.K Window.Roots Window.Settling Window.FiniteHits Window.Slots

-- On the logarithmic ratio interval [lo,hi), these five small tests
-- guarantee one polynomial pair can be used for every pair of rows.
def Ready (lo hi m d L : ℕ) :=
  (L+13*(d+1)+2)*16*m < 2*(L*(d+1)) ∧ d<15*m ∧
  wrBits d (L+1)+2≤1048572 ∧ 3*d+L+3≤1048572 ∧
  d+1≤9*lo ∧ d+1+hi≤10*(m-1)
instance (lo hi m d L : ℕ) : Decidable (Ready lo hi m d L) := by
  unfold Ready
  infer_instance

theorem covered {lo hi m d L x y : ℕ}
    (ok : Ready lo hi m d L) (hx : strong x) (hy : strong y)
    (near : (2:ℤ)^(10*x.log2) ∣ (y:ℤ)-x)
    (lower : lo*x.log2≤y.log2) (upper : y.log2<hi*x.log2) : False := by
  obtain ⟨price,small,large,pay,left,right⟩ := ok
  have room : (d+1+L+(perStep 16+1)*(d+1)+2)*16*m < 2*(L*(d+1)) := by
    rw [show perStep 16=11 by decide,show d+1+L+(11+1)*(d+1)+2=L+13*(d+1)+2 by ring]
    exact price
  obtain ⟨A,B,p,q,ne,diag⟩ := tight_pair (by decide) rfl room
  obtain ⟨j,le,win⟩ := first_order (y:=y) (large.trans (late hx)) p q diag ne small
  have baseCost := pay.trans (late hx)
  have e := Nat.mul_le_mul_right x.log2 left
  have f := Nat.mul_le_mul_right x.log2 right
  apply against hx hy near p q diag win
  · nlinarith only [baseCost,e,lower]
  · apply le_trans _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left le m))
    nlinarith only [baseCost,f,upper]

theorem ready1 : Ready 10 11 11 88 101993 := by decide +kernel
theorem ready2 : Ready 11 13 12 96 121249 := by decide +kernel
theorem ready3 : Ready 13 17 14 112 164753 := by decide +kernel
theorem ready4 : Ready 17 27 19 152 302633 := by decide +kernel
theorem ready5 : Ready 27 48 30 241 377761 := by decide +kernel
theorem ready6 : Ready 48 91 53 428 473100 := by decide +kernel
theorem ready7 : Ready 91 173 100 816 499906 := by decide +kernel
theorem ready8 : Ready 173 303 187 1556 496452 := by decide +kernel
theorem ready9 : Ready 303 438 316 2711 484415 := by decide +kernel

theorem nine_ranges {x y : ℕ} (hx : strong x) (hy : strong y)
    (near : (2:ℤ)^(10*x.log2) ∣ (y:ℤ)-x)
    (lower : 10*x.log2≤y.log2) (upper : y.log2<384*x.log2) : False := by
  by_cases h1 : y.log2<11*x.log2
  · exact covered ready1 hx hy near (by omega) h1
  by_cases h2 : y.log2<13*x.log2
  · exact covered ready2 hx hy near (by omega) h2
  by_cases h3 : y.log2<17*x.log2
  · exact covered ready3 hx hy near (by omega) h3
  by_cases h4 : y.log2<27*x.log2
  · exact covered ready4 hx hy near (by omega) h4
  by_cases h5 : y.log2<48*x.log2
  · exact covered ready5 hx hy near (by omega) h5
  by_cases h6 : y.log2<91*x.log2
  · exact covered ready6 hx hy near (by omega) h6
  by_cases h7 : y.log2<173*x.log2
  · exact covered ready7 hx hy near (by omega) h7
  by_cases h8 : y.log2<303*x.log2
  · exact covered ready8 hx hy near (by omega) h8
  by_cases h9 : y.log2<438*x.log2
  · exact covered ready9 hx hy near (by omega) h9
  omega

end Window.Witness
