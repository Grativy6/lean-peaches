import Advice10
namespace Window.Digit
open Finset Seven BinarySlices.Ticket

-- The hinted scorer must at least handle phases 2 and 8 with one table.
-- The fully informed one must at least handle phase 2.
def single (q a : ℕ) :=
  let l := List.range q
  l.any fun c => l.any fun r => stepR q a c r &&
    l.any fun s => l.any fun b => triple q [0,a,c,r,s,b] c (a+r) (b+s)

def opposite (q a : ℕ) :=
  let l := List.range q
  l.any fun c => l.any fun r => stepR q a c r &&
   l.any fun s => stepS q a c r s &&
    l.any fun b => stepB q a c r s b &&
     l.any fun d => stepD q a c r s b d

variable {q : ℕ} {w : Weights}

theorem first_test (p : passes q w 2) (e : w 1=0) :
    trio q [0,w 2,w 8,w 7,w 5,w 4,w 6] (w 8) (w 2+w 7) (w 4+w 5) := by
  have m := first_mem e
  have a := stage p m
  norm_num [amount,e] at a
  exact a

theorem double_test (p : passes q w 2) (r : passes q w 8) (e : w 1=0) :
    blocks q (w 2) (w 4) (w 8) (w 6) (w 7) (w 5) := by
  refine ⟨first_test p e,?_⟩
  have m := first_mem e
  have a := stage r m
  norm_num [amount,e] at a
  exact a

theorem first_visible (p : passes q w 2) (e : w 1=0) (bound : ∀ k,w k<q) :
    single q (w 2)=true := by
  obtain ⟨x,y,z⟩ := first_test p e
  have l (k : ℕ) := List.mem_range.mpr (bound k)
  have sub : [0,w 2,w 8,w 7] ⊆ [0,w 2,w 8,w 7,w 5,w 4,w 6] := by simp
  have sub' : [0,w 2,w 8,w 7,w 5,w 4] ⊆ [0,w 2,w 8,w 7,w 5,w 4,w 6] := by simp
  exact List.any_eq_true.mpr ⟨_,l 8,List.any_eq_true.mpr ⟨_,l 7,
    Bool.and_eq_true_iff.mpr ⟨pair_ok (restrict x sub),List.any_eq_true.mpr ⟨_,l 5,
      List.any_eq_true.mpr ⟨_,l 4,triple_ok (restrict x sub') (restrict y sub') (restrict z sub')⟩⟩⟩⟩⟩

theorem double_visible (p : passes q w 2) (r : passes q w 8) (e : w 1=0)
    (bound : ∀ k,w k<q) : opposite q (w 2)=true := by
  obtain ⟨a,b,c,d⟩ := survives (double_test p r e)
  have l (k : ℕ) := List.mem_range.mpr (bound k)
  exact List.any_eq_true.mpr ⟨_,l 8,List.any_eq_true.mpr ⟨_,l 7,
    Bool.and_eq_true_iff.mpr ⟨a,List.any_eq_true.mpr ⟨_,l 5,
      Bool.and_eq_true_iff.mpr ⟨b,List.any_eq_true.mpr ⟨_,l 4,
        Bool.and_eq_true_iff.mpr ⟨c,List.any_eq_true.mpr ⟨_,l 6,d⟩⟩⟩⟩⟩⟩⟩⟩

end Window.Digit
