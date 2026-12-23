import RightHeight
import RightDigits

namespace Stripes.Binary
open Slide Expansion SquareTest
open Window.Roots (places)

variable {a m r h t i b u w y l R : ℕ}

/-- Any witness has a lower bound on the size of its offset. -/
theorem offset_length (ok : Witness b m t i w u) (side : b ≤ 1) (size : u < 2^l) :
    m+4 < 4*i+2*i.log2+2*l := by
  have ok' : Witness b m (right w i.log2 m u) i w u := by
    rwa [right,← ok.form]
  have := sample_height ok' side size
  omega

theorem overhead (big : 3 ≤ h) : 2*h+2 ≤ 2^h := by
  induction h,big using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ];omega

theorem right_bound (ok : Witness b m (right a h m y) i w u)
    (side : b ≤ 1) (late : 28 ≤ m) (order : OrderTwo r (y:ℤ)) (size : y < 2^l) :
    m < 9*2^(h+2*r)+2*l := by
  by_contra! room
  have slack := (covers late).2
  have early := size.trans_le (Nat.pow_le_pow_right (by decide)
    (by omega : l ≤ m-m.log2))
  obtain ⟨width,ceiling⟩ := index_ceiling ok early late order
  have low := ok.large
  have cost := overhead (by omega : 3 ≤ h+2*r)
  rw [pow_succ 2 (h+2*r)] at ceiling
  have high := sample_height ok side size
  omega

/-- A variable-width family over every dyadic anchor. No eventual
    cutoff is hidden in the certificate. -/
theorem right_exact (late : 28 ≤ m) (order : OrderTwo r (y:ℤ)) (size : y < 2^l)
    (budget : 9*2^(h+2*r)+2*l ≤ m) (fit : right a h m y ≤ 2^(m-1)) :
    Full m (right a h m y) := by
  have both (b : ℕ) (side : b ≤ 1) :
      (places (row b m (right a h m y))).card=row b m (right a h m y) := by
    by_contra loss
    obtain ⟨i,w,u,ok⟩ := of_loss late side fit loss
    exact budget.not_gt (right_bound ok side late order size)
  exact ⟨by simpa [row] using both 0 (by decide),by simpa [row,add_comm] using both 1 (by decide)⟩

theorem right_grid (late : 28 ≤ m) (size : y < 2^l) (budget : 9*2^(h+2*R)+2*l ≤ m)
    (fit : right a h m y ≤ 2^(m-1)) (loss : ¬Full m (right a h m y)) :
    2^(R+1) ∣ y := by
  by_contra no
  obtain ⟨r,ord⟩ := OrderTwo.exists_of_ne (show (y:ℤ) ≠ 0 by
    intro zero
    exact no (by rw [show y=0 by omega];simp))
  have top : r ≤ R := by
    by_contra! bad
    exact no (by exact_mod_cast dvd_trans (pow_dvd_pow (2:ℤ) bad) ord.lower)
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : h+2*r ≤ h+2*R)
  exact loss (right_exact late ord size (by omega) fit)

theorem right_interval (late : 28 ≤ m) (pos : 0 < y) (budget : 10*2^h*y^2 ≤ m)
    (fit : right a h m y ≤ 2^(m-1)) : Full m (right a h m y) := by
  obtain ⟨r,ord⟩ := OrderTwo.exists_of_ne (show (y:ℤ) ≠ 0 by omega)
  have low : 2^r ≤ y := Nat.le_of_dvd pos (by exact_mod_cast ord.lower)
  have first : 2^(h+2*r) ≤ 2^h*y^2 := by
    rw [pow_add,mul_comm 2 r,pow_mul]
    gcongr
  apply right_exact late ord (Nat.lt_two_pow_self (n:=y)) _ fit
  rw [mul_assoc] at budget
  have plus := Nat.two_pow_pos h
  by_cases base : y=1 ∧ 2^h=1
  · rw [base.1,base.2] at first
    omega
  have last : 2*y ≤ 2^h*y^2 := by
    have step : 2 ≤ 2^h*y := by
      by_cases one : y=1
      · rw [one,mul_one];omega
      exact le_trans (by omega : 2 ≤ y) (Nat.le_mul_of_pos_left y plus)
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ step
  omega

end Stripes.Binary
