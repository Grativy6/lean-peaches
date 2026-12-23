import SearchWidth
import FiniteCriterion

noncomputable section
namespace Stripes.Density
open Window.Roots Window.Settling Stripes.Phase
open scoped Classical

variable {k N h a d : ℕ}

theorem skipped (single : k < 2^N) (large : 4 ≤ h) (small : tri N < 2^h)
    (lo : a < 2^d) (skip : ¬Visit k N h a d) :
    loss (cleared k) a d=0 ∧
    ¬Visit k N h a (d+1) ∧ ¬Visit k N h (a+2^d) (d+1) := by
  have le : size k a (d+1) + size k (a+2^d) (d+1) ≤ size k a d :=
    Stripes.split _ _ _
  have pair : size k a d = size k a (d+1) + size k (a+2^d) (d+1) ∨
      size k a (d+1) + size k (a+2^d) (d+1) + 2 ≤ size k a d :=
    loss_zero_or_two_le _ _ _
  change size k a d - (size k a (d+1) + size k (a+2^d) (d+1))=0 ∧ _
  by_cases low : size k a d < 2
  · unfold Visit
    omega
  have miss := fun mark => skip (And.intro (Nat.le_of_not_lt low) mark)
  have later : h ≤ d := by by_contra! early;exact miss (Or.inl early)
  have spare : surplus k a d ≤ 1 := by
    by_contra! big
    exact miss (Or.inr (Or.inl big))
  have absent : a ∉ watch k N h := fun mem => miss (Or.inr (Or.inr mem))
  have other : a+2^d ∉ watch k N h := by
    intro mem
    have bound := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
    have := Nat.pow_le_pow_right (by decide : 0<2) later
    omega
  have ep := expanded (k:=k) lo
  have pos : 1 ≤ rank k a d := by omega
  have room := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp pos
  rw [one_mul] at room
  have inside : a+2^d ≤ k := by have := Nat.two_pow_pos d;omega
  have bound : d+1 ≤ N := by
    by_contra! past
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : N ≤ d)
    omega
  have leftLo : a < 2^(d+1) := by rw [pow_succ];omega
  have rightLo : a+2^d < 2^(d+1) := by rw [pow_succ];omega
  have left : 1 ≤ surplus k a (d+1) := by
    by_contra! bad
    exact absent (watched leftLo large small bound ⟨by omega,by omega⟩)
  have right : 1 ≤ surplus k (a+2^d) (d+1) := by
    by_contra! bad
    exact other (watched rightLo large small bound ⟨inside,by omega⟩)
  have el := expanded (k:=k) leftLo
  have er := expanded (k:=k) rightLo
  obtain ⟨u,v⟩ := child_ranks k a d
  have someSpace := (budget k lo).1
  have cap : surplus k a (d+1) ≤ 1 ∧ surplus k (a+2^d) (d+1) ≤ 1 := by
    split at someSpace <;> omega
  have ranks : rank k a d ≤ rank k a (d+1) + rank k (a+2^d) (d+1) + 1 := by omega
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨_,early|more|mark⟩
    · omega
    · omega
    · exact absent mark
  · rintro ⟨_,early|more|mark⟩
    · omega
    · omega
    · exact other mark

/-- Only expand marked cells. Early stopping in an unmarked
    subtree cannot discard any later loss. -/
def pruned (k N h a d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    if Visit k N h a d then
      loss (cleared k) a d + pruned k N h a (d+1) n + pruned k N h (a+2^d) (d+1) n
    else 0

theorem empty_subtree (single : k < 2^N) (large : 4 ≤ h) (small : tri N < 2^h)
    (lo : a < 2^d) (skip : ¬Visit k N h a d) (n : ℕ) :
    lost (cleared k) a d n=0 := by
  induction n generalizing a d with
  | zero => rfl
  | succ n ih =>
    obtain ⟨zero,l,r⟩ := skipped single large small lo skip
    rw [lost,zero,ih (by rw [pow_succ];omega) l,ih (by rw [pow_succ];omega) r]

theorem pruned_eq (single : k < 2^N) (large : 4 ≤ h) (small : tri N < 2^h)
    (lo : a < 2^d) (n : ℕ) :
    pruned k N h a d n = lost (cleared k) a d n := by
  induction n generalizing a d with
  | zero => rfl
  | succ n ih =>
    rw [pruned]
    split
    · rw [lost,ih (by rw [pow_succ];omega : a < 2^(d+1)),
          ih (by rw [pow_succ];omega : a+2^d < 2^(d+1))]
    · exact (empty_subtree single large small lo (by assumption) _).symm

theorem count_pruned (single : k < 2^N) (large : 4 ≤ h) (small : tri N < 2^h) :
    (places k).card + pruned k N h 0 0 (horizon k) = k := by
  rw [pruned_eq single large small (by decide)]
  exact total_loss k

theorem selected_depth (k : ℕ) :
    (places k).card + pruned k (k.log2+1) (short (k.log2+1)) 0 0 (horizon k) = k :=
  count_pruned Nat.lt_log2_self (short_fits _).1 (short_fits _).2

end Stripes.Density
