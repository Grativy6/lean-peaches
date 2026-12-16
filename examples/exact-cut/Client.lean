import Keys
import OneFixed

/-! Use the same three designs and the same initial, intact prime report
as Room B. The query source is allowed to lose a single entry after that. -/
namespace OneLoss
open MissingReply

def position (n : ℕ) (q : Address) : ℕ :=
  if q.2 then mate n q.1 else key n q.1

theorem distinct {n : ℕ} (hi : 1 ≤ n) : Function.Injective (position n) := by
  have a := pair_bounds hi
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  have cover := all_three (by unfold different;decide : different 0 1 2)
  rcases cover i with rfl|rfl|rfl <;> rcases cover j with rfl|rfl|rfl <;>
    cases b <;> cases c <;> first | rfl | simp [position] at eq; omega

theorem actual {n : ℕ} (hi : 1 ≤ n) : Pairs (reply n) (position n) := by
  refine ⟨distinct hi,?_⟩
  rintro ⟨i,b⟩ j
  cases b
  · exact low_targets hi i j
  exact high_targets hi i j

theorem only (n : ℕ) : onlySix (reply n) (position n) := by
  intro x i j ne
  have here := four_positions ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with a|a|a|a
  · exact .inl ⟨false,a⟩
  · exact .inl ⟨true,a⟩
  · exact .inr ⟨false,a⟩
  exact .inr ⟨true,a⟩

/-- k+1 blocks of six visits. The chapter's index is two smaller.
The common prime view is read before any record disappears. -/
theorem both_prices (k e f h : ℕ) :
    (∀ i, BinarySlices.Ticket.view (6*k+4) i = BinarySlices.Ticket.view (6*k+4) 0) ∧
    (can (reply (6*k+4)) h e (OneLoss.start ℕ f) ↔ e+3*f+3 ≤ h) ∧
    ((∃ xs, fixed (reply (6*k+4)) xs e f ∧ xs.length ≤ h) ↔ 2 * fixedCost e f ≤ h) :=
  ⟨every_six_tie k,adaptive (actual (by omega)) f e h,
   fixed_price (actual (by omega)) (only _) e f h⟩

theorem addresses : [position 4 (0,false),position 4 (0,true),position 4 (1,false),
    position 4 (1,true),position 4 (2,false),position 4 (2,true)] = [1,64,16,49,32,33] := by
  decide +kernel

theorem one_flip : (can (reply 4) 6 0 (OneLoss.start ℕ 1) ∧
    ¬can (reply 4) 5 0 (OneLoss.start ℕ 1)) ∧
    ((∃ xs, fixed (reply 4) xs 0 1 ∧ xs.length ≤ 10) ∧
    ¬∃ xs, fixed (reply 4) xs 0 1 ∧ xs.length ≤ 9) := by
  have live (h : ℕ) := (both_prices 0 0 1 h).2
  exact ⟨⟨(live 6).1.mpr (by decide),fun a => (by decide : ¬0+3*1+3 ≤ 5) ((live 5).1.mp a)⟩,
    ⟨(live 10).2.mpr (by decide),fun a =>
      (by decide : ¬2 * fixedCost 0 1 ≤ 9) ((live 9).2.mp a)⟩⟩

#print axioms both_prices
#print axioms one_flip
end OneLoss
