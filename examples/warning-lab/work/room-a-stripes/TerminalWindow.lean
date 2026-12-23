import SampleWindows

noncomputable section
namespace Stripes.SquareTest
open Expansion

variable {t m q s : ℕ}

/-- The counter starts from a multiple of every applicable block length. -/
theorem block_multiple (hi : s ≤ m) (lo : q ≤ s) :
    2^(m-s) ∣ extent m q := by
  rw [extent]
  exact pow_dvd_pow _ (by omega)

theorem room_at_end {t B T : ℕ} (multiple : B ∣ T)
    (fit : t ≤ T) (live : 0 < t%B) : t+B ≤ T+t%B := by
  obtain ⟨d,rfl⟩ := multiple
  have same := Nat.mod_add_div t B
  have h : t/B+1 ≤ d := by
    by_contra! bad
    have := Nat.mul_le_mul_left B (by omega : d ≤ t/B)
    omega
  have := Nat.mul_le_mul_left B h
  rw [Nat.mul_add,mul_one] at this
  omega

theorem WindowAt.last_gap (late : 28 ≤ m) (fit : t ≤ extent m q)
    (window : WindowAt m q t s) :
    t+length m < extent m q+margin m m.log2 := by
  have top := window.limit
  have above := (covers late).2
  have add := room_at_end (block_multiple (by omega) window.start) fit window.pos
  unfold length
  rcases top.eq_or_lt with eq|less
  · subst s
    exact add.trans_lt (Nat.add_lt_add_left window.edge _)
  have space : 2*2^(m-m.log2) ≤ 2^(m-s) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := window.left
  omega

/-- Every end of a dyadic multiplier range has a full interval on its
    left, leaving only the tiny margin at the start of the last block. -/
theorem terminal (late : 28 ≤ m) (lo : 2 ≤ q) (hi : q ≤ m.log2)
    (fit : t ≤ extent m q) (endAt : extent m q+margin m m.log2 ≤ t+length m) :
    Full m t := by
  by_contra bad
  obtain ⟨s,window⟩ := must_fit late lo hi fit bad
  exact (window.last_gap late fit).not_ge endAt

theorem half_terminal (late : 28 ≤ m) (fit : t ≤ 2^(m-1))
    (endAt : 2^(m-1)-2^(m-m.log2)+2^(m+m.log2-2^m.log2) ≤ t) :
    Full m t := by
  have pos := (covers late).1
  apply terminal late (by decide : 2 ≤ 2) (by omega)
  · rwa [half_range late]
  rw [half_range late,margin,length]
  omega

theorem short_margin (late : 28 ≤ m) :
    256*margin m m.log2 ≤ length m := by
  have rule (p : ℕ) (above : 4 ≤ p) : 2*p+8 ≤ 2^p := by
    induction p,above using Nat.le_induction with
    | base => decide
    | succ p _ ih => rw [pow_succ];omega
  have enough := rule m.log2 (covers late).1
  have hi := Nat.log2_self_le (show m≠0 by omega)
  rw [length,margin,show (256:ℕ)=2^8 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Stripes.SquareTest
