import ReadLength

namespace Stripes.Left
open Expansion

variable {t m s a b i j r k : ℕ}

/-- Position 1 is the most significant of m padded digits. -/
def atDigit (m t j : ℕ) := t.testBit (m-j)

def inspectBits (m t : ℕ) :=
  (prefixValue m (headLength m) t % 2^(headLength m-1), t%2)

theorem drop_first (late : 28 ≤ m) (t : ℕ) :
    inspectBits m t=seen m (t%2^(m-1)) := by
  obtain ⟨lo,_,hi⟩ := head_room late
  have step : 2^(m-1)=2^(m-headLength m)*2^(headLength m-1) := by
    rw [← pow_add,show m-headLength m+(headLength m-1)=m-1 by omega]
  have low : 2 ∣ 2^(m-1) := by
    simpa only [pow_one] using pow_dvd_pow 2 (by omega : 1 ≤ m-1)
  rw [inspectBits,seen,prefixValue,prefixValue,Nat.mod_mod_of_dvd _ low,step,
    Nat.mod_mul_right_div_self]

theorem endpoints (late : 28 ≤ m) (fit : t ≤ 2^(m-1)) :
    openCase m t ↔ openCase m (t%2^(m-1)) := by
  rcases fit.eq_or_lt with eq|lt
  · rw [eq,Nat.mod_self]
    have divides := pow_dvd_pow 2 (by omega : m-4 ≤ m-1)
    have first : zeros m (2^(m-1)) 4 9 := by
      rw [zeros,Nat.mod_eq_zero_of_dvd divides]
      exact Nat.two_pow_pos _
    exact iff_of_true (Or.inr (Or.inl first)) (Or.inr (Or.inl (by simp [zeros])))
  rw [Nat.mod_eq_of_lt lt]

theorem same_reading (late : 28 ≤ m) (one : a ≤ 2^(m-1)) (two : b ≤ 2^(m-1))
    (eq : inspectBits m a=inspectBits m b) : openCase m a ↔ openCase m b := by
  rw [drop_first late,drop_first late] at eq
  exact (endpoints late one).trans ((same_screen late eq).trans (endpoints late two).symm)

theorem all_completions (late : 28 ≤ m) (one : a ≤ 2^(m-1)) (two : b ≤ 2^(m-1))
    (closed : ¬openCase m a) (eq : inspectBits m a=inspectBits m b) : Full m b :=
  Classical.byContradiction fun bad => closed ((same_reading late one two eq).mpr (must_open late two bad))

theorem zeros_iff (room : s+r ≤ m) (t : ℕ) :
    zeros m t s r ↔ ∀ j, s < j → j ≤ s+r → atDigit m t j=false := by
  rw [read_zeros room,prefixValue]
  constructor
  · intro eq j lo hi
    have d := congrArg (fun x : ℕ => x.testBit (s+r-j)) eq
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.zero_testBit,
      decide_eq_true (by omega : s+r-j<r),Bool.true_and] at d
    rw [atDigit,show m-j=s+r-j+(m-(s+r)) by omega]
    exact d
  intro all
  apply Nat.eq_of_testBit_eq
  intro v
  rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.zero_testBit]
  by_cases small : v<r
  · have bit := all (s+r-v) (by omega) (by omega)
    rw [atDigit,show m-(s+r-v)=v+(m-(s+r)) by omega] at bit
    simp [bit]
  simp [small]

def lastPos (s : ℕ) := if s=4 then 13 else 2*s+6

theorem last_inc (above : 4 ≤ a) (lt : a < b) : lastPos a < lastPos b := by
  unfold lastPos
  split_ifs <;> omega

theorem last_range (late : 28 ≤ m) (low : 4 ≤ s) (hi : s ≤ m.log2) :
    s < lastPos s ∧ lastPos s ≤ headLength m ∧ headLength m < m := by
  have h := head_room late
  have a : s < lastPos s := by unfold lastPos;split <;> omega
  have b : lastPos s ≤ lastPos m.log2 := by
    rcases hi.eq_or_lt with eq|lt
    · rw [eq]
    exact (last_inc low lt).le
  exact ⟨a,b,by omega⟩

def blank (m t s : ℕ) := ∀ j, s < j → j ≤ lastPos s → atDigit m t j=false

theorem read_blank (late : 28 ≤ m) (t : ℕ) :
    openCase m t ↔ front m t ∨ ∃ s, 4 ≤ s ∧ s ≤ m.log2 ∧ blank m t s := by
  have lo := (covers late).1
  have eq4 : zeros m t 4 9 ↔ blank m t 4 := zeros_iff (by omega) t
  have rest (s : ℕ) (start : 5 ≤ s) (le : s ≤ m.log2) :
      zeros m t s (s+6) ↔ blank m t s := by
    have space := (covers late).2
    rw [zeros_iff (by omega),blank,lastPos,ite_eq_right (by omega : s≠4),
       show s+(s+6)=2*s+6 by omega]
  rw [openCase,eq4]
  apply or_congr_right
  constructor
  · rintro (first|⟨s,low,hi,ok⟩)
    · exact ⟨4,le_rfl,lo,first⟩
    exact ⟨s,by omega,hi,(rest s low hi).mp ok⟩
  rintro ⟨s,low,hi,ok⟩
  rcases low.eq_or_lt with eq|lt
  · exact Or.inl (eq.symm ▸ ok)
  exact Or.inr ⟨s,lt,hi,(rest s lt hi).mpr ok⟩

/-- This position can change the screen, while every other digit is fixed. -/
def needed (m j : ℕ) := ∃ a b : ℕ, 0 < a ∧ a ≤ 2^(m-1) ∧ 0 < b ∧ b ≤ 2^(m-1) ∧
    openCase m a ∧ ¬openCase m b ∧ ∀ x, x ≠ m-j → a.testBit x=b.testBit x

end Stripes.Left
