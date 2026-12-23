import FindAll

/- Fresh evaluations of the two-sample search. No previously checked
   list is substituted. The run count stays unbounded. -/
namespace Window.Samples
open Window.Warning Window.K
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

-- Isolate eight initial endings per kernel computation. The memory
-- cost of a check then follows one block, rather than the whole tree.
def group (m q : ℕ) : Prop :=
  ∀ j : Fin 8, let k := 2*m+1
    scan k 5 (Block.stop m) ((Block.stop m).log2+1) (low k + (8*q+j.val)) 0 = []

instance (m q : ℕ) : Decidable (group m q) := by unfold group;infer_instance

theorem gather (m : ℕ) (bit : (2*m+1).log2 = 5)
    (a : group m 0) (b : group m 1) (c : group m 2) (d : group m 3) :
    later m = [] := by
  have all (q : ℕ) (h : q < 4) : group m q := by
    rcases (by omega : q=0 ∨ q=1 ∨ q=2 ∨ q=3) with rfl|rfl|rfl|rfl <;> assumption
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro n hn
  rw [later,above,between,bit,List.mem_flatMap] at hn
  obtain ⟨i,hi,hi'⟩ := hn
  rw [List.mem_range] at hi
  have e := all (i/8) (by omega) ⟨i%8,by omega⟩
  dsimp only at e
  rw [Nat.div_add_mod] at e
  rw [e] at hi'
  exact List.not_mem_nil hi'

end Window.Samples
