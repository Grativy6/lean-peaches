import OrderTwo
import Mathlib.Algebra.Polynomial.Div

/- An integral extrapolation test. There is no division by a
   Vandermonde determinant. One short factor is cancelled per step. -/
noncomputable section
namespace Stripes.Slide
open Polynomial Finset

variable {P Q : ℤ[X]} {n l h e : ℕ} {a b : ℤ} {s : Finset ℕ}

theorem cancel_short (nz : ¬ (2:ℤ)^(l+1) ∣ a)
    (deep : (2:ℤ)^(h+l) ∣ a*b) : (2:ℤ)^h ∣ b := by
  obtain ⟨i,ord⟩ := OrderTwo.exists_of_ne (show a ≠ 0 by rintro rfl;simp at nz)
  have small : i ≤ l := by
    by_contra! too
    exact nz (dvd_trans (pow_dvd_pow _ too) ord.lower)
  exact ord.cancel_lower (dvd_trans (pow_dvd_pow _ (by omega)) deep)

theorem small_zero (div : (2:ℤ)^h ∣ a) (small : a.natAbs < 2^h) : a=0 := by
  by_contra ne
  have dv := Int.natAbs_dvd_natAbs.mpr div
  rw [Int.natAbs_pow] at dv
  exact (Nat.not_le.mpr small) (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) dv)

/-- A bound on every coefficient from n+1 on passes to the quotient
    from n on. Work down from the leading coefficient. -/
theorem quotient_tail (eq : P-C (P.eval a)=(X-C a)*Q)
    (high : ∀ j, n+1 ≤ j → (2:ℤ)^h ∣ P.coeff j) :
    ∀ j, n ≤ j → (2:ℤ)^h ∣ Q.coeff j := by
  intro j ge
  let top := j+Q.natDegree+1
  refine Nat.decreasingInduction' (motive:=fun i => (2:ℤ)^h ∣ Q.coeff i)
    (n:=top) ?_ (by unfold top;omega) ?_
  · intro i _ near after
    have sub := congrArg (fun R => R.coeff (i+1)) eq
    simp only [coeff_sub,coeff_C_succ,sub_zero,coeff_X_sub_C_mul] at sub
    have dv := high (i+1) (by omega)
    rw [sub] at dv
    exact (dvd_sub_left (dvd_mul_of_dvd_right after a)).mp dv
  · rw [coeff_eq_zero_of_natDegree_lt (by unfold top;omega)]
    exact dvd_zero _

def Apart (l : ℕ) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ (2:ℤ)^(l+1) ∣ (x:ℤ)-y

theorem short_inputs (low : ∀ x ∈ s, x ≤ 2^l) : Apart l s := by
  intro x left y right ne dv
  have lo := low x left
  have hi := low y right
  have eq := small_zero dv (by rw [pow_succ];omega)
  omega

/-- Each extra evaluation saves one coefficient test. The conclusion
    covers the entire polynomial, in particular its value at zero. -/
theorem extrapolate (size : n ≤ s.card) (sep : Apart l s)
    (high : ∀ j, n ≤ j → (2:ℤ)^h ∣ P.coeff j)
    (values : ∀ x ∈ s, (2:ℤ)^(h+n*l) ∣ P.eval (x:ℤ)) :
    C ((2:ℤ)^h) ∣ P := by
  induction n generalizing s P with
  | zero => exact (C_dvd_iff_dvd_coeff _ _).mpr fun j => high j (Nat.zero_le _)
  | succ n ih =>
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < s.card)
    obtain ⟨R,division⟩ := X_sub_C_dvd_sub_C_eval (a:=(y:ℤ)) (p:=P)
    have rest : n ≤ (s.erase y).card := by rw [card_erase_of_mem hy];omega
    have separated : Apart l (s.erase y) := fun i li j lj =>
      sep i (mem_of_mem_erase li) j (mem_of_mem_erase lj)
    have next (x : ℕ) (mem : x ∈ s.erase y) :
        (2:ℤ)^(h+n*l) ∣ R.eval (x:ℤ) := by
      obtain ⟨diff,hx⟩ := mem_erase.mp mem
      have sub := congrArg (eval (x:ℤ)) division
      simp only [eval_sub,eval_C,eval_mul,eval_X] at sub
      apply cancel_short (sep x hx y hy diff)
      rw [← sub] -- the sample budget loses just l
      have both := dvd_sub (values x hx) (values y hy)
      rwa [Nat.succ_mul,← add_assoc] at both
    have tail := ih rest separated (quotient_tail division high) next
    have fact : (2:ℤ)^h ∣ P.eval (y:ℤ) :=
      dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) (values y hy)
    rw [← sub_add_cancel P (C (P.eval (y:ℤ))),division]
    exact dvd_add (dvd_mul_of_dvd_right tail _) (map_dvd C fact)

theorem extrapolate_zero (size : n ≤ s.card) (low : ∀ x ∈ s, x ≤ 2^l)
    (high : ∀ j, n ≤ j → (2:ℤ)^h ∣ P.coeff j)
    (values : ∀ x ∈ s, (2:ℤ)^(h+n*l) ∣ P.eval (x:ℤ)) :
    (2:ℤ)^h ∣ P.eval 0 := by
  rw [← coeff_zero_eq_eval_zero]
  exact (C_dvd_iff_dvd_coeff _ _).mp
    (extrapolate size (short_inputs low) high values) 0

end Stripes.Slide
