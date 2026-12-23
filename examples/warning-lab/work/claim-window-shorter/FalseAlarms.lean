import Inverse
import Mathlib.Tactic

namespace Window.Meters
open Window.K Window.Warning Window.Warning.Lift

variable {k m n a b : ℕ}

-- Allow composite moduli, including factors in common with k!.
theorem congruence (k : ℕ) {M x y : ℕ} (same : x ≡ y [MOD M]) :
    k.factorial * K.choose x k ≡ k.factorial * K.choose y k [MOD M] ∧
    k.factorial * ways x k ≡ k.factorial * ways y k [MOD M] := by
  induction k with
  | zero => simp [K.choose,zero_limit,Nat.ModEq]
  | succ k ih =>
    obtain ⟨c,w⟩ := ih
    have rule (n : ℕ) :
        (k+1).factorial * K.choose n k + (k+1).factorial * K.choose n (k+1) =
          (n+1) * (k.factorial * K.choose n k) := by
      rw [Nat.factorial_succ]
      linear_combination k.factorial * (adjacent n k)
    have old {u v : ℕ} (h : k.factorial*u ≡ k.factorial*v [MOD M]) :
        (k+1).factorial*u ≡ (k+1).factorial*v [MOD M] := by
      rw [Nat.factorial_succ,Nat.mul_assoc,Nat.mul_assoc]
      exact h.mul_left _
    have new : (k+1).factorial * K.choose x (k+1) ≡
        (k+1).factorial * K.choose y (k+1) [MOD M] := by
      apply Nat.ModEq.add_left_cancel (old c)
      rw [rule,rule]
      exact (same.add_right _).mul c
    rw [increment,increment,Nat.mul_add,Nat.mul_add]
    exact ⟨new,(old w).add new⟩

theorem zero_witness (hk : 0<k) (a : ℕ) : ∃ n, 2^a ∣ ways n k := by
  have hi : k<2*2^k.log2 := by
    have h := Nat.lt_log2_self (n:=k)
    rwa [pow_succ'] at h
  have r : response (2^k.log2) 0 k%2=1 := by
    rw [response,ite_eq_left (Nat.log2_self_le hk.ne')]
    cases k-2^k.log2 <;> rfl
  have u := reaches _ _ _ a 0 hi r
  rw [Nat.zero_mod] at u
  exact ⟨_,Nat.dvd_of_mod_eq_zero u⟩

-- One arithmetic progression of rows works for all sufficiently
-- large exponents in an infinite arithmetic progression.
theorem repeatable (hk : 0<k) (hm : 0<m) :
    ∃ r t u : ℕ, 0<t ∧ ∀ n b, n ≡ r [MOD k.factorial*m] → u≤b → t∣b →
      ways n k ≡ 2^b [MOD m] := by
  obtain ⟨a,z,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.mul_pos (Nat.factorial_pos k) hm).ne'
  have cop := Nat.coprime_two_left.mpr odd
  have cz := cop.pow_left a
  obtain ⟨x,h⟩ := zero_witness hk a
  obtain ⟨r,l,p⟩ := Nat.chineseRemainder cz x 0
  refine ⟨r,z.totient,a,Nat.totient_pos.mpr odd.pos,?_⟩
  intro n b same high multiple
  apply Nat.ModEq.mul_left_cancel' (Nat.factorial_ne_zero k)
  rw [e] at same ⊢
  obtain ⟨s,w⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cz).mpr same
  apply (Nat.modEq_and_modEq_iff_modEq_mul cz).mp
  constructor
  · have u := (congruence k (s.trans l)).2
    exact u.trans (((Nat.modEq_zero_iff_dvd.mpr h).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 high)).symm).mul_left _)
  · have u := (congruence k (w.trans p)).2
    obtain ⟨i,rfl⟩ := multiple
    rw [pow_mul]
    apply u.trans
    have goal := (Nat.ModEq.pow_totient cop).pow i
    rw [one_pow] at goal
    exact goal.symm.mul_left _

end Window.Meters
