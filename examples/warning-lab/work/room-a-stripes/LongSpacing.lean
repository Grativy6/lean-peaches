import BothWaits

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {M E F : ℕ}

def pattern11 (a : ℕ) := if a=138 then 1936 else if a=394 then 1986 else 1850

theorem exact11 (p : Prefix A a n) (c : Choice A (start a 0) (rate a 0) x C D W)
    (stop : Stops A x E) (late : onset a ≤ n) (endAt : n+14 ≤ M) (read : Readable a 0 M y) :
    n+11 < E ↔ block y n 11=pattern11 a := by
  rw [zero_test p (by decide) (read_choice p (by decide) c) stop
    (starts_late p (by decide) c stop late) endAt read (by decide : 11 ≤ 14)]
  have small : block y n 11 < 2^11 := Nat.mod_lt _ (Nat.two_pow_pos _)
  rcases p.base with rfl|rfl|rfl <;> norm_num [shift,pattern11] <;> omega

theorem no_overlap (base : a=138 ∨ a=394 ∨ a=650) :
    ∀ i : Fin 11, 0 < i.val →
      pattern11 a / 2^i.val ≠ pattern11 a % 2^(11-i.val) := by
  rcases base with rfl|rfl|rfl <;> decide +kernel

theorem overlap_value (le : i ≤ 11) (n y : ℕ) :
    block y n 11 / 2^i = block y (n+i) 11 % 2^(11-i) := by
  have first := Nat.mod_mod_of_dvd (y/2^n) (pow_dvd_pow 2 le)
  have mid : block y n 11%2^i = y/2^n%2^i := first
  have high : block y n 11%2^(i+(11-i))=y/2^n%2^(i+(11-i)) := by
    rw [Nat.add_sub_of_le le]
    exact Nat.mod_mod _ _
  have eq := (Stripes.Continue.digit_agree mid (11-i)).mp high
  have lt : block y n 11 / 2^i < 2^(11-i) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,Nat.sub_add_cancel le]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [Nat.mod_eq_of_lt lt] at eq
  rw [eq,block,pow_add,← Nat.div_div_eq_div_mul,Nat.mod_mod_of_dvd _
    (pow_dvd_pow 2 (Nat.sub_le 11 i))]

/-- Two positions needing more than eleven extra bits in the same
    family must be at least eleven places apart. -/
theorem spaced {A' C' D' W' : ℕ}
    (p : Prefix A a n) (p' : Prefix A' a m)
    (c : Choice A (start a 0) (rate a 0) x C D W)
    (d : Choice A' (start a 0) (rate a 0) z C' D' W')
    (l : Stops A x E) (r : Stops A' z F) (gt : n < m)
    (first : n+11 < E) (second : m+11 < F) : n+11 ≤ m := by
  by_contra! close
  have past := p.old
  have late := (early_order p c l).1.mp (by omega)
  obtain ⟨y,read⟩ := read_some p.base (by decide : 0 < 2) (by omega : 40 ≤ m+14)
  have u := (exact11 p c l late (by omega) read).mp first
  have v := (exact11 p' d r (by omega) le_rfl read).mp second
  have eq := overlap_value (by omega : m-n ≤ 11) n y
  rw [Nat.add_sub_of_le gt.le,u,v] at eq
  exact no_overlap p.base ⟨m-n,by omega⟩ (by simp;omega) eq

end Stripes.BorrowTime
