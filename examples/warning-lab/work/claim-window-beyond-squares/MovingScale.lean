import LogPanel
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

variable {L k n s : ℕ}

theorem cube (L : ℕ) (large : 16≤L) : 2*L^3≤2^L := by
  induction L, large using Nat.le_induction with
  | base => decide
  | succ u big ih =>
    have d : (u+1)^3≤2*u^3 := by
      have a := Nat.pow_le_pow_left (by omega : 16*(u+1)≤17*u) 3
      rw [mul_pow,mul_pow] at a
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0<16^3)
      rw [←mul_assoc]
      exact a.trans (Nat.mul_le_mul_right _ (by decide))
    rw [pow_succ 2 u];omega

theorem moving (pos : 0<k) (hit : Extra n k) (later : n≠2*k+1)
    (tall : onset s≤n.log2+1) : (2^s*k)^2≤n := by
  have past := (after_halfway k n pos hit).resolve_left later
  by_cases big : onset s≤k
  · obtain ⟨_,b,paid⟩ := (power_iff ..).mp hit
    have wide := (scale_ready big).2.1
    exact clock_scale tall big (Later.of_power (by omega) (by omega) paid)
  let L := n.log2+1
  have high : 16≤L := (Nat.pow_le_pow_right (by decide : 0<2)
    (by unfold budgetBits;omega : 4≤budgetBits s)).trans tall
  have cheap : (2^s)^2≤L := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<2)
      (by unfold budgetBits;omega : s*2≤budgetBits s)).trans tall
  have cap : L^3≤n := by
    have m : 2^L≤2*n := by
      unfold L;rw [pow_succ'];exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
    exact Nat.le_of_mul_le_mul_left ((cube L high).trans m) (by decide)
  rw [mul_pow]
  exact le_trans (Nat.mul_le_mul cheap
      (Nat.pow_le_pow_left ((Nat.le_of_not_ge big).trans tall) 2)) (by rwa [←pow_succ'])

theorem by_allowance (pos : 0<k) (hit : Extra n k) (later : n≠2*k+1)
    (wide : 2^onset s≤k) : (2^s*k)^2≤n := by
  have past := (after_halfway k n pos hit).resolve_left later
  exact moving pos hit later ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((wide.trans (by omega : k≤n)).trans_lt Nat.lt_log2_self)).le

theorem closed_band (s k n : ℕ) (wide : 2^onset s≤k) (cut : n < 4^s*k^2) :
    Extra n k ↔ n=2*k+1 := by
  constructor
  · intro hit
    by_contra no
    have z := by_allowance ((Nat.two_pow_pos _).trans_le wide) hit no wide
    rw [mul_pow,←pow_mul,mul_comm s,pow_mul] at z
    exact cut.not_ge z
  rintro rfl
  exact halfway k

theorem binomial_band_scaled (s k n : ℕ) (wide : 2^onset s≤k) (cut : n < 4^s*k^2) :
    (∃ b : ℕ, (∑ i∈range (k+1),n.choose i)=2^b) ↔ n≤k ∨ n=2*k+1 := by
  rw [←standard_count]
  by_cases small : n≤k
  · exact iff_of_true ⟨n,saturated _ _ small⟩ (Or.inl small)
  rw [←closed_band _ _ _ wide cut,power_iff,and_iff_right (by omega : k<n),or_iff_right small]

end Window.Beyond
