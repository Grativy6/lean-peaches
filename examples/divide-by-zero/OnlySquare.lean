import TeamCube
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Three flags, n ordered slots, one choice per bit pattern and
   repetitions allowed. All subtractions below are on natural numbers. -/
namespace OnlySquare

def loss (n : ℕ) := (2^n)^3 - (2^n-1)^3

open scoped Classical in
/-- This is the difference of the actual cardinalities from TeamCube. -/
theorem lost_addresses (n : ℕ) :
    Fintype.card (TeamCube.Address n 3) -
    Fintype.card (TeamCube.Fibre n (Finset.univ : Finset (Fin 3))) = loss n := by
  rw [TeamCube.all_addresses, TeamCube.full_report_count, pow_mul]
  rfl

/-- Write x = 2^n. The rearranged expansion avoids truncated subtraction. -/
theorem difference_of_cubes {x : ℕ} (hx : 1 ≤ x) :
    (x^3 - (x-1)^3) + 3*x = 3*x^2 + 1 := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  rw [hu, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have h : (u+1)^3 = u^3 + (3*u^2+3*u+1) := by ring
  rw [h, Nat.add_sub_cancel_left]
  ring

/-- If a square is 1 modulo 2^(k+1), one of its two neighbors
    is divisible by 2^k. One factor of two can go to the other side. -/
theorem neighbouring_multiple {y k : ℕ} (hy : 1 ≤ y)
    (h : 2 * 2^k ∣ y^2 - 1) : 2^k ∣ y-1 ∨ 2^k ∣ y+1 := by
  have even : 2 ∣ y*y-1 := by
    rw [← sq]
    exact dvd_trans (dvd_mul_right 2 _) h
  have pos : 1 ≤ y*y := Nat.mul_pos hy hy
  have odd : Odd y := (Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega : (y*y)%2 = 1))).1
  have parity := Nat.odd_iff.mp odd
  have factors : y^2-1 = (y-1)*(y+1) := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    rw [hu,Nat.succ_eq_add_one,Nat.add_sub_cancel]
    rw [show (u+1)^2 = u*(u+1+1)+1 by ring, Nat.add_sub_cancel]
  rw [factors] at h
  have peel (a b : ℕ) (ha : a%4=2) (hm : 2*2^k ∣ a*b) : 2^k ∣ b := by
    have hc : Nat.Coprime 2 (a/2) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    apply (hc.pow_left k).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 by decide)
    rw [← mul_assoc, show 2*(a/2)=a by omega]
    exact hm
  rcases (show (y-1)%4=2 ∨ (y+1)%4=2 by omega) with h₁ | h₂
  · exact Or.inr (peel _ _ h₁ h)
  · rw [mul_comm (y-1)] at h
    exact Or.inl (peel _ _ h₂ h)

/-- Between 3m and 4m there is no multiple of m. -/
theorem gap {m z : ℕ} (lo : 3*m < z) (hi : z < 4*m) : ¬ m ∣ z := by
  intro hd
  have hs : m ∣ z-3*m := Nat.dvd_sub hd (dvd_mul_left m 3)
  have := Nat.le_of_dvd (by omega : 0 < z-3*m) hs
  omega

/-- Once m > 4 the possible root would sit strictly between two
    consecutive multiples of m, even after expanding by one on each side. -/
theorem trapped {m y : ℕ} (hm : 4 < m)
    (eqn : y^2 + 3*(2*m) = 3*(2*m)^2+1) :
    3*m+1 < y ∧ y+1 < 4*m := by
  have bound : (3*m+1)^2 < y^2 := by nlinarith
  have top : y^2 < (4*m-1)^2 := by
    have h : 4*m-1+1 = 4*m := by omega
    have j : (4*m-1)^2 + 8*m = (4*m)^2 + 1 := by
      nlinarith [congrArg (fun z : ℕ => z^2) h]
    nlinarith
  constructor
  · by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) bound
  · by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left (by omega : 4*m-1 ≤ y) 2)) top

theorem no_later_square {k y : ℕ} (hk : 3 ≤ k) (he : loss (k+1) = y^2) : False := by
  let m := 2^k
  have hm : 4 < m := lt_of_lt_of_le (show 4 < 2^3 by decide)
    (Nat.pow_le_pow_right (by decide) hk)
  have power : 2^(k+1) = 2*m := by rw [pow_succ, mul_comm]
  unfold loss at he
  rw [power] at he
  have eqn := difference_of_cubes (show 1 ≤ 2*m by omega)
  rw [he] at eqn
  obtain ⟨lo,hi⟩ := trapped hm eqn
  have hd : 2*m ∣ y^2-1 := by
    refine ⟨3*(2*m-1), ?_⟩
    have h : y^2 = 2*m*(3*(2*m-1))+1 := by
      nlinarith [congrArg (fun z : ℕ => m*z) (show 2*m-1+1=2*m by omega)]
    rw [h,Nat.add_sub_cancel]
  rcases neighbouring_multiple (by omega : 1 ≤ y) hd with h|h
  · exact gap (m:=m) (z:=y-1) (by omega) (by omega) h
  · exact gap (m:=m) (z:=y+1) (by omega) hi h

theorem square_iff (n : ℕ) :
    (∃ y : ℕ, loss n = y^2) ↔ n = 0 ∨ n = 3 := by
  constructor
  · rintro ⟨y,he⟩
    match n with
    | 0 => exact Or.inl rfl
    | 1 =>
      change 7 = y^2 at he
      by_cases h : y ≤ 2 <;> nlinarith
    | 2 =>
      change 37 = y^2 at he
      by_cases h : y ≤ 6 <;> nlinarith
    | 3 => exact Or.inr rfl
    | k+4 => exact (no_later_square (k:=k+3) (by omega) he).elim
  · rintro (rfl|rfl)
    · exact ⟨1,by decide⟩
    · exact ⟨13,by decide⟩

theorem only_three (n : ℕ) (hn : 0 < n) : (∃ y : ℕ, loss n = y^2) ↔ n = 3 := by
  rw [square_iff]
  omega

open scoped Classical in
/-- The same claim for the actual difference of the finite address sets. -/
theorem square_loss_in_cube (n : ℕ) (hn : 0 < n) :
    (∃ y : ℕ, Fintype.card (TeamCube.Address n 3) -
      Fintype.card (TeamCube.Fibre n (Finset.univ : Finset (Fin 3))) = y^2) ↔ n = 3 := by
  rw [lost_addresses, only_three n hn]

/-- Dropping the power-of-two hypothesis changes the answer. -/
theorem other_side_length :
    (105 : ℕ)^3 - 104^3 = 181^2 ∧ ∀ n : ℕ, 2^n ≠ 105 := by
  constructor
  · decide
  · intro n e
    have hs : ∃ y : ℕ, loss n = y^2 := by
      refine ⟨181, ?_⟩
      rw [loss, e]
      decide
    rcases (square_iff n).mp hs with h|h <;> subst n <;> norm_num at e

end OnlySquare
