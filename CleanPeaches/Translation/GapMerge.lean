module
public import CleanPeaches.Translation.Gaps
public import CleanPeaches.Translation.OneWithdrawal
import Mathlib.Tactic

/-! What could a source change? All statements concern a fixed family
of sufficient routes, independent positive facts and additions only. -/
@[expose] public section
namespace CleanPeaches.Gaps
open Finset Withdrawals
variable {α : Type*} [DecidableEq α] {A : Log α} {S T U : Finset α} {x : α}

omit [DecidableEq α] in
theorem monotone (inc : S ⊆ T) (h : ready A S) : ready A T := by
  obtain ⟨I,m,s⟩ := h
  exact ⟨I,m,s.trans inc⟩

/-- A marked fact has an explicit possible future where it changes a no to a yes.
It need not suffice today, or be available from a given source. -/
theorem pivotal : x ∈ needed A S ↔
    ∃ T, ¬future A S T ∧ future A S (insert x T) := by
  constructor
  · intro hx
    obtain ⟨G,hg,p⟩ := mem_biUnion.mp hx
    change x ∈ G at p
    refine ⟨G.erase x,?_,?_⟩
    · intro bad
      obtain ⟨J,j,sub⟩ := (respond A S _).mpr bad
      have e := (minimal_iff.mp hg).2 J (mem_filter.mp j).1 (sub.trans (erase_subset _ _))
      subst J
      exact notMem_erase _ _ (sub p)
    rw [insert_erase p]
    exact (respond A S _).mp ⟨G,hg,Subset.refl _⟩
  rintro ⟨V,no,yes⟩
  by_contra missing
  obtain ⟨I,m,h⟩ := (by_mask A S _).mp yes
  apply no
  apply (by_mask A S _).mpr
  refine ⟨I,m,?_⟩
  intro j v
  exact (mem_insert.mp (h v)).resolve_left (fun e => missing (e ▸ (mem_inter.mp v).2))

theorem possible_change (A : Log α) (S U : Finset α) :
    (∃ T, ¬future A S T ∧ future A S (U ∪ T)) ↔
      ∃ x ∈ U, x ∈ needed A S := by
  constructor
  · rintro ⟨V,no,yes⟩
    obtain ⟨I,m,s⟩ := (by_mask A S _).mp yes
    have lack : ¬ I ∩ needed A S ⊆ V := fun h => no ((by_mask ..).mpr ⟨I,m,h⟩)
    obtain ⟨x,h,w⟩ := not_subset.mp lack
    exact ⟨x,(mem_union.mp (s h)).resolve_right w,(mem_inter.mp h).2⟩
  rintro ⟨x,h,p⟩
  obtain ⟨V,no,yes⟩ := pivotal.mp p
  refine ⟨V,no,?_⟩
  exact monotone (union_subset_union (Subset.refl S)
    (insert_subset (mem_union_left _ h) subset_union_right)) yes

/-- Adding evidence can only remove future distinctions. -/
theorem shrinks (h : S ⊆ T) : needed A T ⊆ needed A S := by
  intro x hx
  obtain ⟨V,miss,hit⟩ := pivotal.mp hx
  apply pivotal.mpr
  refine ⟨T ∪ V,?_,?_⟩
  · rwa [future,← union_assoc,union_eq_right.mpr h]
  rw [future,← union_insert,← union_assoc,union_eq_right.mpr h]
  exact hit

def universeOf (A : Log α) := A.biUnion id

/-- This is a representative of an answer pattern. The representative
can contain facts which were never actually supplied. -/
def representative (A : Log α) (m : Finset α) := universeOf A \ m

theorem represent (A : Log α) (S : Finset α) :
    needed A (representative A (needed A S)) = needed A S := by
  apply (exact_needed ..).mpr
  funext U
  apply propext
  rw [by_mask A S U]
  constructor
  · rintro ⟨I,m,h⟩
    refine ⟨I,m,?_⟩
    intro x hx
    obtain ⟨i,q⟩ := mem_inter.mp hx
    exact (mem_union.mp (h i)).resolve_left (fun a => (mem_sdiff.mp a).2 q)
  rintro ⟨I,m,h⟩
  refine ⟨I,m,?_⟩
  intro x hx
  by_cases q : x ∈ needed A S
  · exact mem_union_right _ (h (mem_inter.mpr ⟨hx,q⟩))
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨I,m,hx⟩,q⟩)

theorem append (e : needed A S = needed A T) (U : Finset α) :
    needed A (S ∪ U) = needed A (T ∪ U) := by
  apply (exact_needed ..).mpr
  funext V
  have h := congrFun ((exact_needed ..).mp e) (U ∪ V)
  simpa only [future,← union_assoc] using h

/-- Combining two summaries needs the common alternatives once more. -/
def combine (A : Log α) (m n : Finset α) := needed A (representative A (m ∩ n))

theorem combined (A : Log α) (S T : Finset α) :
    combine A (needed A S) (needed A T) = needed A (S ∪ T) := by
  have eq : representative A (needed A S ∩ needed A T) =
      representative A (needed A S) ∪ representative A (needed A T) := by
    ext x
    simp only [representative, mem_sdiff,mem_union,mem_inter]
    tauto
  rw [combine,eq,append (represent A S),union_comm S,append (represent A T),union_comm]

end CleanPeaches.Gaps
