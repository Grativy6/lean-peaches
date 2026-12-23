import SeedFloor
import ThinPrice

/- A change of the *complete* count forces a very high value of a
   polynomial cut off well before the address, uniformly in the allowance. -/
noncomputable section
namespace Stripes.Slide
open Polynomial Finset Center Density Frequency Seeds Window.Roots

variable {a k j b c s m d D J R H : ℕ}

def deficit (k : ℕ) := k-(places k).card

def shortMoment (k a J : ℕ) :=
  ∑ i ∈ range (J+1), (w k i:ℚ)/((a:ℚ)-i)

theorem truncate (below : J < a) (low : a ≤ k) (top : Nat.log 2 k ≤ R)
    (cut : H+R ≤ J+1) (hit : High (moment a k 1) H) :
    High (shortMoment k a J) H := by
  have cover : range (J+1) ⊆ (range (k+1)).erase a := by
    intro i hi
    rw [mem_range_succ_iff] at hi
    exact mem_erase.mpr ⟨by omega,mem_range_succ_iff.mpr (by omega)⟩
  have omitted : High
      (∑ i ∈ (range (k+1)).erase a \ range (J+1), (w k i:ℚ)/((a:ℚ)-i)) H := by
    apply High.sum
    intro i mem
    obtain ⟨rest,after⟩ := mem_sdiff.mp mem
    obtain ⟨other,inside⟩ := mem_erase.mp rest
    rw [mem_range_succ_iff] at after inside
    obtain ⟨t,le,price⟩ := natural_difference other.symm
    have small := le.trans ((Nat.log_mono_right (max_le low inside)).trans top)
    exact ((weight inside).div price).high.of_le (by omega)
  simp only [moment,pow_one] at hit
  rw [sum_sdiff_eq_sub cover] at omitted
  simpa only [sub_sub_cancel,shortMoment] using hit.sub omitted

theorem to_segment (below : J < a) (ok : High (shortMoment k a J) H) :
    (2:ℤ)^(vf J+H) ∣ (segment k J).eval (a:ℤ) := by
  have baseDv : (2:ℤ)^vf J ∣ (base J).eval (a:ℤ) := by
    rw [Lift.base_value _ _ below]
    exact dvd_mul_of_dvd_left (factorial_order _).lower _
  rw [← Moments.high_int,← Center.scaled k J a below,Nat.cast_add,add_comm (vf J:ℤ)]
  exact ok.mul (Moments.high_int.mpr baseDv)

theorem from_seed (old : 4 ≤ d) (seed : Seed k a d) (below : J < a)
    (top : Nat.log 2 k ≤ R) (cut : H+R ≤ J+1) (big : 2*(H+R) ≤ a) :
    (2:ℤ)^(vf J+H) ∣ (segment k J).eval (a:ℤ) := by
  have low := (seed_small seed).1
  have small := (Nat.log_mono_right low).trans top
  exact to_segment below (truncate below low top cut
    ((seed_precision old seed).of_le (by omega)))

theorem changed (rule : Scale b s c D m) (rem : k%2^m=b)
    (diff : deficit k ≠ deficit b)
    (top : Nat.log 2 k ≤ R) (cut : H+R ≤ J+1)
    (short : J < 2^s) (big : 2*(H+R) ≤ 2^s) :
    ∃ a, 2^s ≤ a ∧ a ≤ k ∧ (2:ℤ)^(vf J+H) ∣ (segment k J).eval (a:ℤ) := by
  obtain ⟨i,a,start,_,high,low,hit⟩ := (changed_ending rule rem diff).2
  exact ⟨a,high,low,from_seed (rule.1.trans start) hit (short.trans_le high)
    top cut (big.trans high)⟩

end Stripes.Slide
