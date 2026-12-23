import FixedSlopes
import CommonDigits

namespace Stripes.Fixed
open Slide Expansion SquareTest Stripes.Left
open Window.Roots (places)

variable {d a m t : ℕ}

theorem odd_nondyadic (odd : Odd d) (notDiv : ¬ d ∣ a) : NonDyadic a d := by
  intro j bad
  have prime := (Nat.coprime_two_left.mpr odd).symm.pow_right j
  exact notDiv (prime.dvd_of_dvd_mul_right bad)

/-- A concrete slope with repeating binary word 0010000000000000. -/
theorem repeating_sixteen :
    ∃ T : ℕ, ∀ m ≥ T, ∀ t ≤ 2^(m-1),
      Close 8192 65535 m t → Full m t := by
  obtain ⟨T,ok⟩ := rational_windows (by decide : 0 < 65535)
  exact ⟨T,fun m late t fit near => ok m late t fit 8192 near
    (Or.inl (odd_nondyadic (by decide) (by decide)))⟩

theorem concrete (late : 28 ≤ m) (pos : 0 < d) (small : d ≤ 256)
    (fit : t ≤ 2^(m-1)) (close : Close a d m t)
    (admitted : NonDyadic a d ∨ d*t ≤ a*2^m) : Full m t := by
  have both (b : ℕ) (side : b ≤ 1) : (places (row b m t)).card=row b m t := by
    by_contra bad
    obtain ⟨z,i,j,u,depth,tr,start,_⟩ := Group3.from_sixteen late side fit bad
    have lim : t ≤ extent m 2 := by rwa [half_range late]
    have win := tr.window (by omega) lim
    have lo := (Nat.le_log2 (by omega : i≠0)).mpr (by omega : 2^4 ≤ i)
    have nine : zeros m t i.log2 9 := by
      rcases lo.eq_or_lt with eq|lt
      · have h := second_strip tr (by omega) lim eq.symm
        rwa [← eq]
      have strip := later_strip win lt
      exact strip.trans_le (Nat.pow_le_pow_right (by decide)
        (by omega : m-i.log2-(i.log2+6) ≤ m-i.log2-9))
    have room := (covers late).2
    have size := win.limit
    have tight : 2*d*(t%2^(m-i.log2)) < 2^(m-i.log2) := by
      have step := Nat.mul_le_mul_right (t%2^(m-i.log2)) (by omega : 2*d ≤ 2^9)
      apply step.trans_lt
      convert Nat.mul_lt_mul_of_pos_left nine (Nat.two_pow_pos 9) using 1
      rw [← pow_add,Nat.add_sub_of_le (by omega : 9 ≤ m-i.log2)]
    have cost := close_block late size close
    have eq : a*2^m=a*2^i.log2*2^(m-i.log2) := by
      rw [mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
    rw [eq] at cost
    obtain ⟨part,high⟩ := separated pos win.pos (Nat.two_pow_pos _)
      (Nat.div_add_mod t _).symm tight cost
    rw [← eq] at high
    exact admitted.elim (fun nd => nd _ part) high.not_ge
  exact ⟨by simpa [row] using both 0 (by decide),by simpa [row,add_comm] using both 1 (by decide)⟩

theorem thirds (late : 28 ≤ m) (fit : t ≤ 2^(m-1))
    (close : Close 1 3 m t) : Full m t :=
  concrete late (by decide) (by decide) fit close
    (Or.inl (odd_nondyadic (by decide) (by decide)))

end Stripes.Fixed
