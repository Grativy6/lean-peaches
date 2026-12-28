import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
noncomputable section
namespace Reserve
variable {U : Type}
set_option maxHeartbeats 2300000



def Linear (blend : U → U → ℝ → U) (f : U → ℝ) :=
  ∀ x y a, f (blend x y a)=f x+a*f y

def Dual (tag : Nat → U → ℝ) (ids : List Nat) (bank : Nat → U) :=
  ∀ i ∈ ids, tag i (bank i)=1 ∧ ∀ j ∈ ids, j≠i → tag j (bank i)=0

def Null (tests : List (U → ℝ)) (z : U) := ∀ f ∈ tests, f z=0

theorem reduce_law (blend : U → U → ℝ → U) (tag : Nat → U → ℝ)
    (linear : ∀ j, Linear blend (tag j)) (ids : List Nat) (clean : ids.Nodup)
    (bank : Nat → U) (basis : Dual tag ids bank) (tests : List (U → ℝ))
    (valid : ∀ f ∈ tests, Linear blend f) :
    ∃ (kept : List Nat) (items : Nat → U), kept.Nodup ∧ kept ⊆ ids ∧
      ids.length ≤ kept.length + tests.length ∧ Dual tag kept items ∧
      ∀ i ∈ kept, Null tests (items i) := by
  induction tests with
  | nil => exact ⟨ids,bank,clean,fun _ h=>h,by simp,basis,by simp [Null]⟩
  | cons g tail ih =>
    have lg := valid g (by simp)
    have rest (f : U → ℝ) (h : f ∈ tail) := valid f (List.mem_cons_of_mem _ h)
    obtain ⟨s,w,h1,h2,h3,h4,h5⟩ := ih rest
    by_cases pivot : ∃ j ∈ s, g (w j)≠0
    · obtain ⟨j,hj,nz⟩ := pivot
      let adjust (i : Nat) := blend (w i) (w j) (-g (w i)/g (w j))
      refine ⟨s.erase j,adjust,h1.erase _,List.Subset.trans List.erase_subset h2,?_,?_,?_⟩
      · rw [List.length_erase_of_mem hj,List.length_cons];omega
      · intro i hi
        obtain ⟨ne,mem⟩ := h1.mem_erase_iff.mp hi
        constructor
        · unfold adjust
          rw [linear, (h4 i mem).1, (h4 j hj).2 i mem ne];ring
        · intro k hk ki
          obtain ⟨kj,km⟩ := h1.mem_erase_iff.mp hk
          unfold adjust
          rw [linear, (h4 i mem).2 k km ki, (h4 j hj).2 k km kj];ring
      · intro i hi f hf
        have mem := (h1.mem_erase_iff.mp hi).2
        unfold adjust
        rcases List.mem_cons.mp hf with eq|tail0
        · subst f;rw [lg,div_mul_cancel₀ _ nz];ring
        · rw [rest _ tail0,h5 i mem _ tail0,h5 j hj _ tail0];ring
    · refine ⟨s,w,h1,h2,by simp only [List.length_cons];omega,h4,?_⟩
      intro i hi f hf
      rcases List.mem_cons.mp hf with eq|tail0
      · subst f;by_contra ne;exact pivot ⟨i,hi,ne⟩
      exact h5 i hi f tail0

theorem free_law (blend : U → U → ℝ → U) (tag : Nat → U → ℝ)
    (linear : ∀ j, Linear blend (tag j)) (ids : List Nat) (clean : ids.Nodup)
    (bank : Nat → U) (basis : Dual tag ids bank) (tests : List (U → ℝ))
    (valid : ∀ f ∈ tests, Linear blend f) (short : tests.length < ids.length) :
    ∃ z : U, Null tests z ∧ ∃ i ∈ ids, tag i z=1 := by
  obtain ⟨kept,items,_,sub,qty,b,n⟩ := reduce_law blend tag linear ids clean bank basis tests valid
  cases kept with
  | nil => simp at qty;omega
  | cons i tl =>
    have hi : i ∈ i::tl := by simp
    exact ⟨items i,n i hi,i,sub hi,(b _ hi).1⟩
end Reserve
