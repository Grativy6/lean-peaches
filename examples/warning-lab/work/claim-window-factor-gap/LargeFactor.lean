import AfterHalfway
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.ArithmeticFunction.Misc
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {n k p j b : ℕ}

theorem weighted (n k : ℕ) (fit : k≤n) : 2^n*ways n k ≤ 2^k*3^n := by
  let term (i : ℕ) := 1^i*2^(n-i)*n.choose i
  have full : (∑ i ∈ range (n+1),term i)=3^n := by
    simpa only [Nat.cast_id,term] using (add_pow (1:ℕ) 2 n).symm
  rw [standard_count,←full,mul_sum,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ fit))
    (fun i _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  rw [show term i=2^(n-i)*n.choose i by simp [term],←mul_assoc,←pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem low_exponent (fit : k≤n) (eq : ways n k=2^b) : 5*b≤3*n+5*k := by
  have le := Nat.pow_le_pow_left (weighted n k fit) 5
  rw [eq,←pow_add,←pow_mul,mul_pow,←pow_mul,←pow_mul,mul_comm n 5,pow_mul 3] at le
  have u := le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by decide : (3:ℕ)^5≤2^8) n))
  rw [←pow_mul,←pow_add,Nat.pow_le_pow_iff_right (by decide : 1<2)] at u
  omega

/-- A candidate exponent matching the large-prime readings. -/
structure Later (k n b : ℕ) : Prop where
  large : 16≤k
  past : 3*k<n
  has_room : b+n/k<n
  matchesPrime : ∀ p : ℕ, p.Prime → k<p → p∣n.choose k → 2^b ≡ 2^(n%p) [MOD p]

theorem exponent_fits (hk : 16≤k) (hn : 3*k<n) (eq : ways n k=2^b) : b+n/k<n := by
  have l := low_exponent (by omega) eq
  have bound : 16*(n/k)≤n :=
    (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le n k)
  omega

theorem one_column (hp : p.Prime) (hi : j<p) :
    n.choose j ≡ (n%p).choose j [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=n) (k:=j)
  rwa [Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi,Nat.choose_zero_right,mul_one] at h

theorem reduce_row (hp : p.Prime) (gt : k<p) (n : ℕ) :
    ways n k ≡ ways (n%p) k [MOD p] := by
  rw [standard_count,standard_count]
  have card (l : ℕ) (le : l≤k+1) :
      (∑ i ∈ range l, n.choose i) ≡ ∑ i ∈ range l, (n%p).choose i [MOD p] := by
    induction l with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      rw [sum_range_succ,sum_range_succ]
      exact (ih (by omega)).add (one_column hp (by omega))
  exact card _ le_rfl

theorem small_remainder (hp : p.Prime) (gt : k<p) (dv : p∣n.choose k) : n%p<k := by
  by_contra! le
  have h := (one_column (n:=n) hp gt).symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)
  have bad : p ∣ (n%p).factorial := by
    rw [←Nat.choose_mul_factorial_mul_factorial le]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp h) _) _
  exact (Nat.mod_lt n hp.pos).not_ge (hp.dvd_factorial.mp bad)

theorem prime_location (hk : k≤n) (hp : p.Prime) (dv : p∣n.choose k) : p≤n := by
  apply hp.dvd_factorial.mp
  rw [←Nat.choose_mul_factorial_mul_factorial hk]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _

theorem Later.of_power (hk : 16≤k) (hn : 3*k<n) (eq : ways n k=2^b) : Later k n b := by
  refine ⟨hk,hn,exponent_fits hk hn eq,?_⟩
  intro p hp gt dv
  have h := reduce_row hp gt n
  rwa [eq,saturated _ _ (small_remainder hp gt dv).le] at h

end Window.FactorGap
