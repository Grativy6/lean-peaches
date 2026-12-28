import ShortSeven

/- Adapt the geometry of SevenSeed.seed_test and sample_ne_seven from
   Chris Pang and Room A. This proof uses ten digits of the quotient.
   No appeal to the old sixteen-digit incompatibility or off_seven. -/
noncomputable section
namespace Tenth
open Stripes Expansion Slide Stride Center SquareTest Seven
variable {m t a i z u d : ℕ}

theorem short_seed (late : 28 ≤ m) (odd : Odd u) (small : 15*u < unitWidth m)
    (old : 4 ≤ d) (seed : Frequency.Seed (input m u) (7+jump m u) d) :
    High (shortMoment (input m u) (7+jump m u) (cutoff m)) (↑(3*m+6:ℕ)) := by
  let L := unitWidth m
  have live : 0 < u := by obtain ⟨k,eq⟩ := odd;omega
  have pow : 4*L=2^m := four_width late
  have high : input m u ≤ 2^(2*m) := by
    rw [input,show 2*m=m+m by omega,pow_add]
    have left := Nat.mul_lt_mul_of_pos_left (by unfold L at pow;omega :
      unitWidth m+u < 2^m) (Nat.two_pow_pos m)
    omega
  have first := (Nat.log_mono_right high).trans (Nat.log_pow (by decide) (2*m)).le
  have inside := (Frequency.seed_small seed).1
  have close := (Nat.log_mono_right inside).trans first
  have big : 2*(5*m+12) ≤ 7+jump m u := by
    have size := precision_room late
    have lo := Nat.le_mul_of_pos_right (64*L) live
    change 2*(5*m+12) ≤ 7+64*L*u
    omega
  have test : High (shortMoment (input m u) (7+jump m u) (5*m+7)) (↑(3*m+6:ℕ)) :=
    Slide.truncate (by omega : 5*m+7 < 7+jump m u) inside first (by omega)
      ((Seeds.seed_precision old seed).of_le (by omega))
  have rest := drop_tail late odd le_rfl (short_bound late).le
  simpa only [sub_sub_cancel] using test.sub rest

theorem no_seed (late : 28 ≤ m) (odd : Odd u) (small : 15*u < unitWidth m)
    (old : 4 ≤ d) (seed : Frequency.Seed (input m u) (7+jump m u) d) : False :=
  shorter late odd small le_rfl (short_bound late).le (short_seed late odd small old seed)

theorem excludeSeven (late : 28 ≤ m) (fit : t ≤ 2^(m-1))
    (tr : Trace m 2 1 t a i z u) (low : 4 ≤ i)
    (old : 4 ≤ d) (seed : Frequency.Seed (row 1 m t) a d) : i ≠ 7 := by
  have limit : t ≤ extent m 2 := by rw [extent,show m-2+1=m-1 by omega];exact fit
  obtain ⟨v,_,form,square,info⟩ := tr.sample low limit
  rintro rfl
  have hi := info.maxBlock
  have live := info.pos
  rw [show Nat.log2 7=2 by decide] at hi form square
  have one : v=1 := by omega
  subst v
  rw [mul_one] at form
  rw [Nat.cast_one] at square
  have odd := odd_offset late square
  have strict := tr.size
  have addr := tr.address
  rw [start_one] at strict addr
  have scale : 2^(m+7)=8*(64*unitWidth m) := by
    rw [unitWidth,← mul_assoc,show (8:ℕ)*64=2^9 by decide,← pow_add,
      show 9+(m-2)=m+7 by omega]
  rw [scale,mul_assoc 8] at addr
  have above := tr.inside.trans_lt tr.away
  have eq : a=7+jump m u := by unfold jump;omega
  have small : 15*u < unitWidth m := by unfold unitWidth;omega
  rw [form,eq] at seed
  exact no_seed late odd small old seed

end Tenth
