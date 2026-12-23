import PreservedBits
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith

namespace Stripes.Lift
open Window.K

theorem choose_std (n i : ℕ) : Window.K.choose n i = n.choose i := by
  induction n generalizing i with
  | zero => cases i <;> simp [Window.K.choose]
  | succ n ih =>
    cases i with
    | zero => simp [Window.K.choose]
    | succ i => rw [Window.K.choose,ih,ih,Nat.choose_succ_succ]

theorem extra (n i : ℕ) : ways n (i+1) = ways n i + n.choose (i+1) := by
  rw [increment,choose_std]

/-- Clear the denominators in a short interval of the binomial row.
    Each new term uses only the adjacent coefficient ratio. -/
theorem interval_factor (a b s : ℕ) (bound : b+s ≤ a) :
    ∃ D U : ℕ, 0 < D ∧ D ≤ a^s ∧ U ≤ s*a^s ∧ (0 < s → 0 < U) ∧
      D*ways a (b+s) = D*ways a b + a.choose b * U := by
  induction s generalizing b with
  | zero => exact ⟨1,0,by simp,by simp,by simp,by simp,by simp⟩
  | succ s ih =>
    obtain ⟨D,U,d,dc,uc,_,eq⟩ := ih (b+1) (by omega)
    have h : b+1 ≤ a := by omega
    refine ⟨(b+1)*D,(a-b)*(D+U),Nat.mul_pos (by omega) d,?_,?_,?_,?_⟩
    · rw [pow_succ']
      exact Nat.mul_le_mul h dc
    · rw [pow_succ',mul_left_comm]
      apply Nat.mul_le_mul (Nat.sub_le a b)
      rw [Nat.succ_mul]
      omega
    · intro _
      exact Nat.mul_pos (by omega) (by omega)
    · rw [show b+s.succ=b+1+s by omega,mul_assoc,eq,extra]
      calc
        _ = (b+1)*D*ways a b + (a.choose (b+1)*(b+1))*(D+U) := by ring
        _ = _ := by rw [Nat.choose_succ_right_eq,mul_assoc (a.choose b)]

/-- Divisibility of both partial sums forces a small positive product
    to absorb the entire power of two after paying for one binomial. -/
theorem near_contradiction {a b s g p : ℕ} (bound : b+s ≤ a) (gap : 0 < s)
    (size : a < 2^p) (short : p*(s+2) ≤ g)
    (left : 2^g ∣ ways a b) (right : 2^g ∣ ways a (b+s)) : False := by
  obtain ⟨D,U,_,_,uc,pos,eq⟩ := interval_factor a b s bound
  have u := pos gap
  have c := Nat.choose_pos (by omega : b ≤ a)
  have div : 2^g ∣ a.choose b * U := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right left D)).mpr
    rw [← eq]
    exact dvd_mul_of_dvd_right right _
  have cap := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos c u).ne').mp div
  rw [Nat.factorization_mul c.ne' u.ne',Finsupp.add_apply] at cap
  have total : 2^g ≤ a*U := by
    apply (Nat.pow_le_pow_right (by decide : 0<2) cap).trans
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_factorization_choose_le (by omega)) (Nat.le_of_dvd u
      (Nat.ordProj_dvd U 2))
  have small : a*U ≤ a^(s+2) := by
    rw [pow_succ',pow_succ']
    exact Nat.mul_le_mul_left _ (uc.trans (Nat.mul_le_mul_right _ (by omega)))
  have big : a^(s+2) < 2^g := by
    apply (Nat.pow_lt_pow_left size (by omega : s+2 ≠ 0)).trans_le
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) short
  exact (not_lt_of_ge (total.trans small)) big

end Stripes.Lift
