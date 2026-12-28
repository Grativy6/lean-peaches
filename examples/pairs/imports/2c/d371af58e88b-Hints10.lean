import Partition10
namespace Window.Digit

def binary (t : Hint) := ∀ h,phase h → t h≤1
def tier (a b c d : ℕ) :=
  if a=b ∧ b=c ∧ c=d then 20
  else if a=c ∧ b=d then 15
  else if (a=b ∧ c=d) ∨ (a=d ∧ b=c) then 12 else 19

theorem cases_four (a b c d : ℕ) (p : a≤1) (q : b≤1) (r : c≤1) (s : d≤1) :
    sharp a b c d (tier a b c d) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d
  · exact shared_rate 0
  · exact isolated_rate 0 1 (by decide)
  · exact spin (isolated_rate 0 1 (by decide))
  · exact adjacent_rate 0 1 (by decide)
  · exact spin (spin (isolated_rate 0 1 (by decide)))
  · exact opposite_rate 0 1 (by decide)
  · exact spin (adjacent_rate 0 1 (by decide))
  · exact spin (spin (spin (isolated_rate 1 0 (by decide))))
  · exact spin (spin (spin (isolated_rate 0 1 (by decide))))
  · exact spin (spin (spin (adjacent_rate 0 1 (by decide))))
  · exact spin (opposite_rate 0 1 (by decide))
  · exact spin (spin (isolated_rate 1 0 (by decide)))
  · exact spin (spin (adjacent_rate 0 1 (by decide)))
  · exact spin (isolated_rate 1 0 (by decide))
  · exact isolated_rate 1 0 (by decide)
  · exact shared_rate 1

theorem all_bits (t : Hint) (b : binary t) (u : ℕ) :
    budget t u ↔ tier (t 2) (t 4) (t 8) (t 6) ≤ u := by
  apply enough_for (by unfold tier;split_ifs <;> decide)
  exact cases_four _ _ _ _ (b 2 (by unfold phase;decide)) (b 4 (by unfold phase;decide))
    (b 8 (by unfold phase;decide)) (b 6 (by unfold phase;decide))

def bestBit (h : ℕ) := if h≤4 then 1 else 0
def lonely (h : ℕ) := if h=6 then 1 else 0
theorem adjacent (u : ℕ) : budget bestBit u ↔ 12≤u :=
  enough_for (n:=12) (by decide) (adjacent_rate 1 0 (by decide)) u
theorem one_out (u : ℕ) : budget lonely u ↔ 19≤u :=
  enough_for (n:=19) (by decide) (isolated_rate 0 1 (by decide)) u

end Window.Digit
