import MaskBits

namespace Stripes.Left
open Expansion

variable {m s i j k a b : ℕ}

/-- Fill positions 2 through m-1 with ones and erase exactly the window
    under inspection. Leave the low bit even to silence the parity gate. -/
def emptyWindow (m s : ℕ) :=
  (2^(m-1)-1) ^^^ (2^(m-s)-1) ^^^ (2^(m-lastPos s)-1) ^^^ 2^0

theorem mark_low (seen : a.testBit i=true) : 0 < a := by
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad,Nat.zero_testBit] at seen
  contradiction

theorem no_front (even : a.testBit 0=false) : ¬front m a := by
  rw [Nat.testBit_zero] at even
  intro first
  have := Nat.odd_iff.mp first.1
  simp [this] at even

theorem untouched (a : ℕ) (ne : i ≠ k) :
    (a ^^^ 2^k).testBit i = a.testBit i := by
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  simp [Ne.symm ne]

theorem window_digit (late : 28 ≤ m) (start : 4 ≤ s) (hi : s ≤ m.log2)
    (lo : 2 ≤ j) (far : j < m) :
    atDigit m (emptyWindow m s) j=decide (j ≤ s ∨ lastPos s < j) := by
  obtain ⟨l,w,h⟩ := last_range late start hi
  simp only [atDigit,emptyWindow,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow]
  by_cases left : j ≤ s
  · simp [show m-j<m-1 by omega,show ¬m-j<m-s by omega,
      show ¬m-j<m-lastPos s by omega,show 0≠m-j by omega,left]
  by_cases past : lastPos s < j
  · simp [show m-j<m-1 by omega,show m-j<m-s by omega,
      show m-j<m-lastPos s by omega,show 0≠m-j by omega,past]
  simp [show m-j<m-1 by omega,show m-j<m-s by omega,
    show ¬m-j<m-lastPos s by omega,show 0≠m-j by omega,left,past]

theorem window_size (late : 28 ≤ m) (start : 4 ≤ s) (hi : s ≤ m.log2) :
    emptyWindow m s < 2^(m-1) ∧ (emptyWindow m s).testBit 0=false := by
  obtain ⟨l,w,h⟩ := last_range late start hi
  have little (d : ℕ) (low : 1 ≤ d) : 2^(m-d)-1 < 2^(m-1) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m-d ≤ m-1)
    have := Nat.two_pow_pos (m-1)
    omega
  constructor
  · exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
      (little 1 le_rfl) (little s (by omega))) (little (lastPos s) (by omega)))
      (Nat.pow_lt_pow_right (by decide) (by omega : 0 < m-1))
  simp [emptyWindow,
    show 0<m-1 by omega,show 0<m-s by omega,show 0<m-lastPos s by omega]

theorem sensitive_window (late : 28 ≤ m) (start : 4 ≤ s) (hi : s ≤ m.log2)
    (low : s < j) (top : j ≤ lastPos s) : needed m j := by
  let x := emptyWindow m s
  let y := x ^^^ 2^(m-j)
  obtain ⟨l,w,h⟩ := last_range late start hi
  obtain ⟨small,even⟩ := window_size late start hi
  have before : atDigit m x 2=true := by
    rw [show x=emptyWindow m s from rfl,window_digit late start hi le_rfl (by omega)]
    simp [show 2 ≤ s by omega]
  have same (i : ℕ) (ne : i ≠ m-j) : x.testBit i=y.testBit i := (untouched _ ne).symm
  have clear : blank m x s := by
    intro i left right
    rw [show x=emptyWindow m s from rfl,window_digit late start hi (by omega) (by omega)]
    simp [show ¬i ≤ s by omega,show ¬lastPos s < i by omega]
  have flip : atDigit m y j=true := by
    have zero := clear _ low top
    unfold atDigit at zero ⊢
    rw [show y=x ^^^ 2^(m-j) from rfl,Nat.testBit_xor,Nat.testBit_two_pow,zero]
    simp
  have other (i : ℕ) (left : 2 ≤ i) (right : i < m) (away : i ≤ s ∨ lastPos s < i) :
      atDigit m y i=true := by
    rw [atDigit,← same _ (by omega : m-i ≠ m-j)]
    exact (window_digit late start hi left right).trans (decide_eq_true away)
  have tiny : y < 2^(m-1) := Nat.xor_lt_two_pow small
    (Nat.pow_lt_pow_right (by decide) (by omega : m-j < m-1))
  refine ⟨x,y,mark_low before,small.le,mark_low flip,tiny.le,
    (read_blank late _).mpr (Or.inr ⟨s,start,hi,clear⟩),?_,same⟩
  rw [read_blank late]
  rintro (one|⟨k,first,last,ok⟩)
  · exact no_front ((same 0 (by omega)).symm.trans even) one
  obtain ⟨c,d,e⟩ := last_range late first last
  rcases lt_trichotomy k s with lt|eq|gt
  · have := ok (k+1) (by omega) (by omega)
    rw [other _ (by omega) (by omega) (by omega)] at this
    contradiction
  · subst k
    have := ok j low top
    rw [flip] at this
    contradiction
  have := ok (lastPos k) c le_rfl
  rw [other _ (by omega) (by omega) (Or.inr (last_inc start gt))] at this
  contradiction

theorem covers_digit (late : 28 ≤ m) (lo : 5 ≤ j) (hi : j ≤ headLength m) :
    needed m j := by
  let s := min (j-1) m.log2
  have early := (covers late).1
  have start : 4 ≤ s := by unfold s;omega
  have below : s ≤ m.log2 := min_le_right _ _
  apply sensitive_window late start below (by unfold s;omega : s < j)
  by_cases eq : s=m.log2
  · rw [eq];exact hi
  have x : s=j-1 := by unfold s at *;omega
  have := (last_range late start below).1
  omega

end Stripes.Left
