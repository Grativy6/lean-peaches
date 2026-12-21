import Spaces

/- At every interior count, the two arms fit on disjoint pasts.
   Single changes need at least half, rounded up. The extreme
   counts occupy one history each. -/
namespace FreePlan
open GapWord Pattern Finset Masks Fill Spaces ArmFloor
variable {N f : ℕ} {x y : Word → ℕ}

def shared (S : Finset Word) (x y : Word → ℕ) :=
  S.filter (fun p => x p≠0 ∧ y p≠0)

structure Right (N f : ℕ) (x y : Word → ℕ) : Prop where
  sum : (∑ p∈byCount N f, y p)=(byCount N f).card
  cap : ∀ p∈byCount N f, x p+y p≤3
  common : (shared (byCount N f) x y).card ≤ target N f

theorem make (h : small N x) (f : ℕ) : ∃ y, Right N f x y := by
  let S := byCount N f
  by_cases e : f=0 ∨ f=1 ∨ N≤f
  · let m := S.card - S.card/2
    obtain ⟨T,g,t⟩ := exists_subset_card_eq (show m≤S.card by unfold m;omega)
    obtain ⟨v,total,cap,part⟩ := distribute g (show S.card ≤ T.card*2 by rw [t];unfold m;omega)
    refine ⟨v,total,?_,?_⟩
    · intro p a
      obtain ⟨l,q⟩ := (by_count _ _ _).mp a
      have := (count_le p).trans (in_range p)
      have i := alone h p l (by omega)
      have := cap p
      omega
    have sub : shared S x v ⊆ active S v :=
      fun p a => mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.2⟩
    apply (card_le_card (sub.trans part)).trans
    rw [t]
    unfold m S target
    rw [total_count]
    rcases e with e|e|e
    · subst f;simp
    · subst f
      rw [Nat.choose_one_right]
      by_cases eq : N=1
      · subst N;decide
      simp [Ne.symm eq]
    rcases eq_or_lt_of_le e with eq|lt
    · subst f;simp
    rw [Nat.choose_eq_zero_of_lt lt];simp
  push Not at e
  obtain ⟨v,total,cap,part⟩ := distribute sdiff_subset (space h (f:=f) (by omega) (by omega))
  have sep (p : Word) (a : p∈S) (ne : v p≠0) : x p=0 := by
    have t := (mem_sdiff.mp (part (mem_filter.mpr ⟨a,ne⟩))).2
    by_contra d
    exact t (mem_filter.mpr ⟨a,d⟩)
  refine ⟨v,total,?_,?_⟩
  · intro p a
    by_cases z : v p=0
    · obtain ⟨l,c⟩ := (by_count _ _ _).mp a
      rw [z,add_zero]
      exact (h _ f).2.1 p ((member _ _ _ _).mpr ⟨l,rfl,c⟩)
    rw [sep p a z,zero_add]
    exact cap p
  have zero : shared S x v=∅ := by
    refine eq_empty_iff_forall_notMem.mpr (fun p m => ?_)
    obtain ⟨a,u,z⟩ := mem_filter.mp m
    exact u (sep p a z)
  rw [show shared (byCount N f) x v=∅ from zero,card_empty]
  exact Nat.zero_le _

structure Game (N : ℕ) (x y : Word → ℕ) : Prop where
  left : small N x
  right : ∀ f, Right N f x y

theorem exists_game (N : ℕ) : ∃ x y, Game N x y := by
  obtain ⟨x,h⟩ := choose_left N
  choose y legal using make (N:=N) (x:=x) h
  let v := fun p => y (changes p) p
  refine ⟨x,v,h,fun f => ?_⟩
  have e (p) (m : p∈byCount N f) : v p = y f p := by
    simp [v,((by_count _ _ _).mp m).2]
  have eq : shared (byCount N f) x v=shared (byCount N f) x (y f) :=
    filter_congr fun p m => by rw [e p m]
  refine ⟨(sum_congr rfl e).trans (legal f).sum,fun p m => ?_,?_⟩
  · rw [e p m];exact (legal f).cap _ m
  rw [eq];exact (legal f).common

end FreePlan
