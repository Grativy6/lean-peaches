module
public import CleanPeaches.Translation.GapMerge
import Mathlib.Tactic

/-! The answer to a disjunction of complete routes can depend on facts
supplied by different sources. Two current verdicts alone can be lossy. -/
@[expose] public section
namespace CleanPeaches.Gaps
open Finset Withdrawals CorpusReceipt

variable {α : Type*} [DecidableEq α]

theorem settled (A : Log α) (S : Finset α) : ∅ ∈ gaps A S ↔ ready A S := by
  have h := respond A S ∅
  simpa [ready,future] using h

theorem no_route (S : Finset α) : gaps ∅ S = ∅ := by
  simp [gaps,outstanding,core]

theorem can_finish (A : Log α) (S U : Finset α) :
    (¬ ready A S ∧ ready A (S ∪ U)) ↔
      ∅ ∉ gaps A S ∧ ∃ g ∈ gaps A S, g ⊆ U := by
  rw [settled]
  exact and_congr_right' (respond A S U).symm

/-- A source that can settle an open case now can change a future answer. -/
theorem now_implies_pivotal {A : Log α} {S U : Finset α}
    (openNow : ¬ ready A S) (ok : ready A (S ∪ U)) :
    ∃ x ∈ U, x ∈ needed A S := by
  apply (possible_change A S U).mp
  exact ⟨∅,by simpa [future] using openNow,by simpa [future] using ok⟩

theorem joint_only {A : Log α} {I : Finset α}
    (minimal : I ∈ core 0 A) (large : 1 < I.card) :
    ∃ S T, ¬ ready A S ∧ ¬ ready A T ∧ ready A (S ∪ T) := by
  obtain ⟨x,h⟩ := card_pos.mp (by omega : 0 < I.card)
  obtain ⟨p,m⟩ := minimal_iff.mp minimal
  have smaller (U : Finset α) (sub : U ⊆ I) (low : U.card < I.card) : ¬ ready A U := by
    rintro ⟨J,k,t⟩
    rw [m J k (t.trans sub)] at t
    exact low.not_ge (card_le_card t)
  refine ⟨{x}, I.erase x,smaller _ (singleton_subset_iff.mpr h) (by simpa),?_,?_⟩
  · exact smaller _ (erase_subset _ _) (by rw [card_erase_of_mem h];omega)
  exact ⟨I,p, by simp [h]⟩

theorem verdicts_iff (A : Log α) :
    (∃ join : Prop → Prop → Prop, ∀ S T,
       join (ready A S) (ready A T) ↔ ready A (S ∪ T)) ↔
    ∀ I ∈ core 0 A, I.card ≤ 1 := by
  constructor
  · rintro ⟨join,correct⟩ I minimal
    by_contra! large
    obtain ⟨S,T,a,b,c⟩ := joint_only minimal large
    have pass := (correct S T).mpr c
    have e : ready A T = ready A S := propext (iff_of_false b a)
    rw [e] at pass
    exact a (by simpa using (correct S S).mp pass)
  intro tiny
  refine ⟨Or,fun S T => ?_⟩
  constructor
  · exact fun h => h.elim (monotone subset_union_left) (monotone subset_union_right)
  intro yes
  obtain ⟨I,m,s⟩ := (reduce _ _).mpr yes
  have p := (minimal_iff.mp m).1
  by_cases sub : I ⊆ S
  · exact .inl ⟨I,p,sub⟩
  obtain ⟨x,i,no⟩ := not_subset.mp sub
  refine .inr ⟨I,p,?_⟩
  intro y yi
  rw [card_le_one.mp (tiny I m) y yi x i]
  exact (mem_union.mp (s i)).resolve_left no

/-- A single mandatory conjunction exposes precisely its missing facts. -/
theorem conjunction (I S : Finset α) : needed {I} S = I \ S := by
  have eq : gaps {I} S = {I \ S} := by
    ext x
    rw [gaps,Withdrawals.minimal_iff]
    simp [outstanding]
    exact fun e _ => e.symm
  rw [needed,eq]
  simp

end CleanPeaches.Gaps
