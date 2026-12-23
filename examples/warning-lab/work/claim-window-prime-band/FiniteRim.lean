import Exceptions

namespace Window.PrimeBand
open Window.Growing

variable {s i j k p b : ℕ}

theorem base_diff (i j : ℕ) :
    ((2:ℤ)^(i-min i j) - (2:ℤ)^(j-min i j)).natAbs < 2^(max i j) := by
  have left := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i-min i j≤max i j)
  have right := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j-min i j≤max i j)
  have a := Nat.two_pow_pos (i-min i j)
  have b := Nat.two_pow_pos (j-min i j)
  have x : (2:ℤ)^(i-min i j)=↑((2:ℕ)^(i-min i j)) := by push_cast;rfl
  have y : (2:ℤ)^(j-min i j)=↑((2:ℕ)^(j-min i j)) := by push_cast;rfl
  rw [x,y]
  omega

theorem term_size (s i j : ℕ) :
    ((-1:ℤ)^(s-j)*(2:ℤ)^(max i j)*stair s j).natAbs=2^(max i j)*stair s j := by
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast,
    Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
  rfl

theorem never_zero (pos : 0 < i) (low : j < s) :
    (entry s i j).natAbs ≠ 0 := by
  intro zero
  have e := Int.natAbs_eq_zero.mp zero
  by_cases u : j=0
  · subst j
    have a := scaled s i 0
    rw [e,mul_zero,pow_zero,right] at a
    have h := Nat.two_pow_pos i
    have l := Nat.one_lt_pow pos.ne' (by decide : 1<2)
    rcases (by omega : (s+1)%2=0 ∨ (s+1)%2=1) with f|f
    · rw [f,Nat.cast_zero,mul_zero] at a;omega
    · rw [f,Nat.cast_one,mul_one] at a
      have g : (1:ℤ)<2^i := by exact_mod_cast l
      omega
  · have p := stair_pos (Nat.pos_of_ne_zero u) low
    have base := base_diff i j
    unfold entry at e
    rw [eq_neg_of_add_eq_zero_left e,Int.natAbs_neg,term_size] at base
    exact base.not_ge (Nat.le_mul_of_pos_right _ p)

theorem tile_cap (si : i < s) (sj : j < s) (pos : 0 < i) :
    (entry s i j).natAbs < 2^(s-1)*(2^(s-2)+1) := by
  unfold entry
  apply (Int.natAbs_add_le _ _).trans_lt
  rw [term_size]
  have a := base_diff i j
  apply (Nat.add_lt_add_right a _).trans_le
  have base := Nat.pow_le_pow_right (by decide : 0<2) (by omega : max i j≤s-1)
  have step := Nat.mul_le_mul base (stair_tight s j (by omega))
  nlinarith

theorem prime_cap (pos : 0 < i) (si : i < s) (sj : j < s)
    (h : p∣(entry s i j).natAbs) :
    p < 2^(s-1)*(2^(s-2)+1) :=
  (Nat.le_of_dvd (Nat.pos_of_ne_zero (never_zero pos sj)) h).trans_lt (tile_cap si sj pos)

end Window.PrimeBand
