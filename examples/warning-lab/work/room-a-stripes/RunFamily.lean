import RunTable
import RunLoss

noncomputable section
namespace Stripes.Run
open Frequency Seeds Window.Settling

variable {a n p b d k : ℕ}

theorem Shape.all_rows (g : Shape a n p) : RowTest a := by
  by_cases large : 65536 ≤ a
  · exact g.row_test large
  have small : n ≤ 16 := g.depth_bound (by omega : a < 2^16)
  have high := g.length
  have bothOk := table_pass ⟨n,by omega⟩ ⟨p,by omega⟩ g.gap high
  have eq : 2^n+2-2^p=a := by have := g.form;omega
  simp only [both,eq,Bool.and_eq_true,Trial.ok] at bothOk
  exact blocks_both (pass_sound g bothOk.1) (pass_sound g bothOk.2)

/-- All address lengths, all parities, all allowances. The one
    candidate cylinder on each parity loses either everywhere or on
    exactly three of its four two-bit extensions. -/
theorem Shape.classify (g : Shape a n p) (parity : b < 2) :
    ∃ d e z, n < d ∧ Pattern a b d e z :=
  g.rule g.all_rows parity

def address (n p : ℕ) := 2^n+2-2^p

theorem family (gap : 3 ≤ p) (high : p < n) (parity : b < 2) :
    ∃ d e z, n < d ∧ Pattern (address n p) b d e z := by
  have shape : Shape (address n p) n p := by
    have := Nat.pow_le_pow_right (by decide : 0<2) high.le
    exact ⟨gap,high,by unfold address;omega⟩
  exact shape.classify parity

theorem Shape.sufficient (g : Shape a n p) (parity : b < 2) :
    ∃ d e x y, cylinder a b d e x ∧ y < 2^(e+1) ∧ y%2^e=x ∧
      ∀ k, k%2^(e+1)=y → Stripes.loss (cleared k) a d=2 :=
  g.paid_word g.all_rows parity

end Stripes.Run
