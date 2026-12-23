import StripeRule

namespace Stripes

/-- The first two columns specify k mod 2^bits. Next come the disk and
    its depth, the cutoff index and the three orders at that cutoff. -/
structure Row where
  b : ℕ
  bits : ℕ
  a : ℕ
  d : ℕ
  n : ℕ
  h : ℕ
  i : ℕ
  j : ℕ

def table : List Row := [
  ⟨14, 7, 10, 7, 12, 19, 19, 20⟩,
  ⟨27, 6, 10, 7, 11, 18, 18, 18⟩,
  ⟨29, 12, 18, 12, 21, 36, 36, 37⟩,
  ⟨46, 6, 10, 7, 11, 18, 18, 18⟩,
  ⟨78, 13, 138, 10, 21, 32, 32, 33⟩,
  ⟨123, 7, 10, 7, 12, 19, 19, 20⟩,
  ⟨187, 9, 138, 8, 15, 23, 23, 24⟩,
  ⟨206, 9, 138, 8, 15, 23, 23, 24⟩,
  ⟨315, 9, 138, 8, 15, 23, 24, 23⟩,
  ⟨334, 9, 138, 8, 15, 23, 24, 23⟩,
  ⟨443, 10, 394, 9, 17, 26, 26, 26⟩,
  ⟨462, 11, 394, 9, 18, 29, 30, 29⟩,
  ⟨571, 10, 138, 9, 17, 26, 26, 26⟩,
  ⟨974, 11, 394, 9, 18, 29, 29, 30⟩,
  ⟨1012, 11, 18, 12, 20, 36, 36, 36⟩,
  ⟨1053, 11, 18, 12, 20, 36, 36, 36⟩,
  ⟨1102, 11, 138, 9, 18, 29, 30, 29⟩,
  ⟨1486, 12, 394, 10, 20, 32, 32, 32⟩,
  ⟨1614, 11, 138, 9, 18, 29, 29, 30⟩,
  ⟨1998, 13, 906, 10, 21, 32, 33, 32⟩,
  ⟨2036, 14, 4114, 13, 24, 41, 42, 41⟩]

def Row.valid (u : Row) : Bool :=
  decide (u.a < 2^u.d) && testClass u.b u.bits u.a u.d u.n u.h u.i u.j

/-- This sufficient rule can be used independently of the original census. -/
def covered (k : ℕ) : Bool := table.any fun row => k % 2^row.bits == row.b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem all_valid : table.all Row.valid := by decide +kernel

theorem covered_gap {k : ℕ} (h : covered k) : 2 ≤ gap (segment k k) := by
  obtain ⟨row,mem,test⟩ := List.any_eq_true.mp h
  have H := List.all_eq_true.mp all_valid row mem
  simp only [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at H
  exact (lost_at (class_split H.2 (eq_of_beq test))).trans (along _ _ _ H.1)

end Stripes
