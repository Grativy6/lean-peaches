import LongRows
import ShortBudget
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 1024
variable {k n b : ℕ}

theorem size (h : Later k n b) : k^2 < 2^46*n := by
  have big := h.large
  have past := h.past
  by_cases long : 2^511≤n
  · exact (long_size h long).trans_le (Nat.mul_le_mul_right _ (by decide))
  by_cases enough : 20≤k
  · obtain ⟨T,ct,tau⟩ := available n
    have sc := use_scale n (by omega)
    have smaller : n.log2<511 := (Nat.log2_lt (by omega)).mpr (by omega)
    have u := sc.short h enough tau
    have cap := short_budget sc ct
    by_contra! high
    have height : 2^22*(n.sqrt+1)≤k := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
      rw [mul_pow,pow_two (n.sqrt+1)]
      exact le_trans (Nat.mul_le_mul_left _ sc.near)
        ((le_of_eq (by ring : (2^22)^2*(4*n) = 2^46*n)).trans high)
    have small : 3*(5*(n.log2+1)*T)^2*100≤91*k := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
      calc
        _ = 90000*(5*(n.log2+1)*T)^4 := by ring
        _ ≤ 90000*(1595^4*n) := Nat.mul_le_mul_left _ cap
        _ ≤ 91^2*(2^46*n) := by
          rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right n (by decide)
        _ ≤ (91*k)^2 := by rw [mul_pow];exact Nat.mul_le_mul_left _ high
    have l := Nat.mul_le_mul_right (n.sqrt+1) (show n.log2+1≤511 by omega)
    omega
  have u := Nat.pow_le_pow_left (by omega : k≤19) 2
  omega

theorem alternative (pos : 0<k) (hit : Extra n k) :
    n=2*k+1 ∨ 3*(k+1)<n ∧ k^2<2^46*n := by
  rcases after_halfway _ _ pos hit with e|past
  · exact Or.inl e
  refine Or.inr ⟨past,?_⟩
  by_cases big : 16≤k
  · obtain ⟨_,b,pay⟩ := (power_iff ..).mp hit
    exact size (b:=b) (Later.of_power big (by omega) pay)
  have lo := Nat.pow_le_pow_left (show k≤15 by omega) 2
  omega

theorem later_long (pos : 0<k) (hit : Extra n k) (skip : n≠2*k+1)
    (long : 2^511≤n) : k^2<256*n := by
  have r := ((alternative pos hit).resolve_left skip).1
  by_cases big : 16≤k
  · obtain ⟨_,b,pay⟩ := (power_iff ..).mp hit
    exact long_size (b:=b) (Later.of_power big (by omega) pay) long
  have small := Nat.pow_le_pow_left (by omega : k≤15) 2;omega

theorem later_wide (big : 2^279≤k) (hit : Extra n k) (skip : n≠2*k+1) :
    k^2<256*n := by
  have pos : 0<k := by omega
  have r := ((alternative pos hit).resolve_left skip).2
  have lo := Nat.pow_le_pow_left big 2
  exact later_long pos hit skip (by omega)

def boundary (k : ℕ) :=
  max (3*(k+1)) (if 2^279≤k then k^2/256 else k^2/2^46)

theorem all_rows (k n : ℕ) (pos : 0<k) (cut : n≤boundary k) :
    Extra n k ↔ n=2*k+1 := by
  refine ⟨fun hit => ?_,fun e => e.symm ▸ halfway k⟩
  by_cases tie : n=2*k+1
  · exact tie
  obtain ⟨early,late⟩ := (alternative pos hit).resolve_left tie
  rw [boundary] at cut
  have e : k^2/2^46<n := (Nat.div_lt_iff_lt_mul (by decide)).mpr
    (by rwa [mul_comm n])
  split at cut
  · next large => have := later_wide large hit tie;omega
  omega

theorem binomial_rows (k n : ℕ) (pos : 0<k) (cut : n≤boundary k) :
    (∃ b : ℕ, (∑ j ∈ range (k+1), n.choose j) = 2^b) ↔
      n≤k ∨ n=2*k+1 := by
  rw [←standard_count]
  by_cases l : k<n
  · rw [←all_rows k n pos cut,power_iff,and_iff_right l,or_iff_right (Nat.not_le.mpr l)]
  exact iff_of_true ⟨n,saturated n k (by omega)⟩
    (Or.inl (by omega))

theorem by_row (n k : ℕ) (pos : 0<k) (cover : 2^46*n≤k^2) :
    Extra n k ↔ n%2=1 ∧ k=n/2 := by
  have enough : n≤boundary k := by
    rw [boundary];split <;> omega
  rw [all_rows k n pos enough]
  omega

theorem any_multiple (k n t : ℕ) (pos : 0<k) (large : 2^46*t≤k) (hit : Extra n k)
    (later : n≠2*k+1) : t*k<n := by
  have x := (alternative pos hit).resolve_left later
  have y := Nat.mul_le_mul_right k large
  rw [mul_assoc] at y
  rw [pow_two] at x
  exact Nat.lt_of_mul_lt_mul_left (y.trans_lt x.2)

theorem long_rows (k n : ℕ) (pos : 0<k) (large : 2^511≤n) (ratio : 256*n≤k^2) :
    Extra n k ↔ n=2*k+1 := by
  refine ⟨fun hit => ?_,fun e => e.symm ▸ halfway k⟩
  by_contra no
  exact (later_long pos hit no large).not_ge ratio

theorem wide_rows (k n : ℕ) (large : 2^279≤k) (ratio : 256*n≤k^2) :
    Extra n k ↔ n=2*k+1 := by
  refine ⟨fun hit => ?_,fun e => e.symm ▸ halfway k⟩
  by_contra no
  exact (later_wide large hit no).not_ge ratio

theorem either_size (k n : ℕ) (pos : 0<k)
    (cut : n≤3*(k+1) ∨ 2^46*n≤k^2 ∨ (2^511≤n ∨ 2^279≤k) ∧ 256*n≤k^2) :
    Extra n k ↔ n=2*k+1 := by
  rcases cut with small | med | ⟨long|wide,ratio⟩
  · exact band_iff k n pos small
  · rw [by_row n k pos med];omega
  · exact long_rows k n pos long ratio
  exact wide_rows k n wide ratio

theorem very_large_example :
    ∀ n≤2^550, Extra n (2^279) ↔ n=2^280+1 := by
  intro n hn
  rw [wide_rows _ _ le_rfl (by omega)]
  omega

end Window.FactorGap
