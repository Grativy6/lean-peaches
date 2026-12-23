import NeverBack
import Reassigned

noncomputable section
namespace Window.Delay
open Stripes Finset Window.Roots Window.Warning

def placesAt (k d r : ℕ) := (points (disk k d r)).card

theorem both_children (k d r : ℕ) :
    placesAt k d r ≤ placesAt k (d+1) r + placesAt k (d+1) (r+2^d) := by
  have h := count_step (disk k d r)
  simpa only [placesAt,disk,nesting,Nat.mul_zero,Nat.add_zero,Nat.mul_one] using h

theorem root_payment (k d : ℕ) :
    (places k).card ≤ ∑ r∈range (2^d), placesAt k d r := by
  induction d with
  | zero =>
    simp only [pow_zero,sum_range_one,placesAt,disk,onDisk,Nat.cast_zero,zero_add,Polynomial.C_0,
      Polynomial.C_1,one_mul,Polynomial.comp_X]
    exact le_rfl
  | succ d ih =>
    rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib]
    refine ih.trans (sum_le_sum ?_)
    intro r _
    rw [Nat.add_comm (2^d) r]
    exact both_children k d r

theorem root_ceiling (k d : ℕ) : (places k).card ≤ available k d :=
  (root_payment k d).trans (sum_le_sum (fun r _ => Stripes.count_bound (disk k d r)))

theorem late {k : ℕ} (hk : 16≤k) (d : ℕ) (s : Finset ℕ)
    (hits : ∀ n∈s, bound k≤n.log2 ∧ Extra n k) : s.card≤available k d :=
  (early_injection hk s hits).trans (root_ceiling _ d)

-- One fixed finite depth works on an entire subclass. The local
-- estimates apply in every later band. The final estimate covers
-- all sufficiently late hits together, across all their bands.
theorem simultaneous (h r b : ℕ) (sm : b<2^r) :
    ∃ p R, r≤p ∧ R<2^p ∧ ∀ k : ℕ, k%2^p=R →
      k%2^r=b ∧
      (∀ d≥p, available k d+2*h≤k) ∧
      (places k).card+2*h≤k ∧
      (16≤k → ∀ s : Finset ℕ,
        (∀ n∈s, bound k≤n.log2 ∧ Extra n k) → s.card+2*h≤k) := by
  obtain ⟨p,R,a,t,rule⟩ := permanent h r b sm
  refine ⟨p,R,a,t,fun k eq => ?_⟩
  obtain ⟨match_r,d⟩ := rule k eq
  exact ⟨match_r,d,(Nat.add_le_add_right (root_ceiling k p) _).trans (d p le_rfl),
    fun hk s hits => (Nat.add_le_add_right (late hk p s hits) _).trans (d p le_rfl)⟩

end Window.Delay
