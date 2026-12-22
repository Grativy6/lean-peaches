import FiveSwaps

/- A different question. Once the run count has passed the divisor test,
   which individual bits of the legal COUNT can certify the extra bit?
   The reader here sees just those bits and knows the candidate promise. -/
namespace Window.Warning
open Window.K

-- Bit indices start at zero. These are the places worth 4 and 16.
theorem two_reads (n : Nat) (h : FiveCandidate n) :
    Extra n 5 ↔ (ways n 5).testBit 2 = false ∧ (ways n 5).testBit 4 = false := by
  rw [five_iff]
  obtain ⟨a,b,c,d,e⟩ := five_table
  rcases (five_candidates n).mp h with rfl|rfl|rfl|rfl|rfl <;> simp only [a,b,c,d,e] <;> decide

-- Within the five low places the 29-run case forces 4, and 59 forces 16.
theorem low_forced (i : Fin 5) :
    ((ways 11 5).testBit i.val ≠ (ways 29 5).testBit i.val ↔ i.val = 2) ∧
    ((ways 11 5).testBit i.val ≠ (ways 59 5).testBit i.val ↔ i.val = 4) := by
  obtain ⟨a,_,_,d,e⟩ := five_table
  rw [a,d,e]
  revert i
  decide +kernel

-- A single bit fails even with the freedom to look above those five.
theorem one_read_collision (i : Nat) :
    ∃ n, FiveCandidate n ∧ ¬ Extra n 5 ∧ (ways 11 5).testBit i = (ways n 5).testBit i := by
  obtain ⟨a,b,c,d,_⟩ := five_table
  have collision : (1024).testBit i = (3473).testBit i ∨
      (1024).testBit i = (16664).testBit i ∨ (1024).testBit i = (146596).testBit i := by
    by_cases h : i < 12
    · have table : ∀ j : Fin 12, (1024).testBit j.val = (3473).testBit j.val ∨
          (1024).testBit j.val = (16664).testBit j.val ∨
          (1024).testBit j.val = (146596).testBit j.val := by decide +kernel
      exact table ⟨i,h⟩
    · have le : 2^12 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      exact Or.inl ((Nat.testBit_lt_two_pow (by omega : 1024 < 2^i)).trans
        (Nat.testBit_lt_two_pow (by omega : 3473 < 2^i)).symm)
  rcases collision with u|u|u
  · exact ⟨14,by unfold FiveCandidate; decide,by rw [five_iff]; decide,by rw [a,b]; exact u⟩
  · exact ⟨19,by unfold FiveCandidate; decide,by rw [five_iff]; decide,by rw [a,c]; exact u⟩
  · exact ⟨29,by unfold FiveCandidate; decide,by rw [five_iff]; decide,by rw [a,d]; exact u⟩

theorem no_single_reader (i : Nat) (read : Bool → Prop) :
    ¬ ∀ n, FiveCandidate n → (read ((ways n 5).testBit i) ↔ Extra n 5) := by
  intro works
  obtain ⟨n,h,bad,same⟩ := one_read_collision i
  have must := (works 11 (by unfold FiveCandidate; decide)).mpr (halfway 5)
  rw [same] at must
  exact bad ((works n h).mp must)

#print axioms two_reads
#print axioms low_forced
#print axioms one_read_collision
#print axioms no_single_reader
end Window.Warning
