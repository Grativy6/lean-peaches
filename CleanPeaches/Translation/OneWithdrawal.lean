module

public import CleanPeaches.Translation.WithdrawalPrice
import Mathlib.Tactic

/-! With one possible withdrawal the exact list has two layers. The second
is an antichain of alternatives containing exactly one minimal alternative. -/
@[expose] public section
namespace CleanPeaches.Withdrawals
open Finset
variable {α : Type*} [DecidableEq α]
variable {A M B : Log α} {I J K : Finset α}

def separate (A : Log α) := ∀ I ∈ A, ∀ J ∈ A, I ⊆ J → I = J

def twoLayers (M B : Log α) :=
  separate M ∧ separate B ∧ ∀ J ∈ B, ∃! I, I ∈ M ∧ I ⊂ J

theorem minimal_iff : I ∈ core 0 A ↔ I ∈ A ∧ ∀ J ∈ A, J ⊆ I → J = I := by
  rw [core,mem_filter]
  refine and_congr_right fun hi => ?_
  have present : I ∈ live A I := hit.mpr ⟨hi,Subset.refl _⟩
  constructor
  · intro small J h s
    have sub : ({I} : Log α) ⊆ live A I := singleton_subset_iff.mpr present
    have e := eq_of_subset_of_card_le sub (by simpa using small)
    have j : J ∈ live A I := hit.mpr ⟨h,s⟩
    rw [← e] at j
    exact mem_singleton.mp j
  intro least
  have sub : live A I ⊆ {I} := fun J h =>
    mem_singleton.mpr (least J (hit.mp h).1 (hit.mp h).2)
  exact (card_le_card sub).trans (by simp)

theorem one_below (good : core 1 A = A) (ok : J ∈ A)
    (large : J ∉ core 0 A) : ∃! I, I ∈ A ∧ I ⊂ J := by
  rw [minimal_iff] at large
  obtain ⟨I,h,s,ne⟩ : ∃ I ∈ A, I ⊆ J ∧ I ≠ J := by
    by_contra! bad
    exact large ⟨ok,bad⟩
  have strict : I ⊂ J := ⟨s,fun h => ne (Subset.antisymm s h)⟩
  have sub : ({I,J} : Log α) ⊆ live A J := insert_subset
    (hit.mpr ⟨h,s⟩) (singleton_subset_iff.mpr (hit.mpr ⟨ok,Subset.refl _⟩))
  have same := eq_of_subset_of_card_le sub (by
    rw [card_pair ne]
    exact (criterion A 1).mp good J ok)
  refine ⟨I,⟨h,strict⟩,?_⟩
  rintro K ⟨m,c⟩
  have k : K ∈ live A J := hit.mpr ⟨m,c.1⟩
  rw [←same,mem_insert,mem_singleton] at k
  exact k.resolve_right (fun e => c.2 (e ▸ Subset.refl _))

theorem inner_minimal (good : core 1 A = A) (ok : J ∈ A)
    (inside : I ∈ A) (lt : I ⊂ J) : I ∈ core 0 A := by
  have large : J ∉ core 0 A := fun h =>
    lt.2 (by rw [(minimal_iff.mp h).2 I inside lt.1])
  have unique := one_below good ok large
  refine minimal_iff.mpr ⟨inside,?_⟩
  intro K h s
  exact unique.unique ⟨h,⟨s.trans lt.1,fun l => lt.2 (l.trans s)⟩⟩ ⟨inside,lt⟩

theorem decompose (A : Log α) (good : core 1 A = A) :
    twoLayers (core 0 A) (A \ core 0 A) := by
  refine ⟨?_,?_,?_⟩
  · intro I p J q
    exact (minimal_iff.mp q).2 I (minimal_iff.mp p).1
  · intro I p J q s
    by_contra bad
    exact (mem_sdiff.mp p).2 (inner_minimal good (mem_sdiff.mp q).1 (mem_sdiff.mp p).1
      ⟨s,fun h => bad (Subset.antisymm s h)⟩)
  intro J h
  obtain ⟨j,large⟩ := mem_sdiff.mp h
  obtain ⟨I,⟨i,lt⟩,unique⟩ := one_below good j large
  exact ⟨I,⟨inner_minimal good j i lt,lt⟩,
    fun K hk => unique K ⟨(minimal_iff.mp hk.1).1,hk.2⟩⟩

theorem assemble (h : twoLayers M B) :
    core 0 (M ∪ B) = M ∧ core 1 (M ∪ B) = M ∪ B ∧ Disjoint M B := by
  obtain ⟨m,b,each⟩ := h
  have notBelow {x y : Finset α} (p : x ∈ M) (q : y ∈ B) (s : y ⊆ x) : False := by
    obtain ⟨z,⟨u,c⟩,_⟩ := each y q
    have eq := m z u x p (c.1.trans s)
    exact c.2 (by rw [eq];exact s)
  have low : core 0 (M ∪ B) = M := by
    ext x
    rw [minimal_iff,mem_union]
    constructor
    · rintro ⟨p,q⟩
      rcases p with p|p
      · exact p
      obtain ⟨z,⟨u,c⟩,_⟩ := each x p
      exact (c.2 (by rw [q z (mem_union_left _ u) c.1])).elim
    intro p
    refine ⟨.inl p,?_⟩
    intro y j s
    rcases mem_union.mp j with a|a
    · exact m y a x p s
    exact (notBelow p a s).elim
  refine ⟨low,(criterion _ _).mpr ?_,disjoint_left.mpr fun _ p q => notBelow p q (Subset.refl _)⟩
  intro J hj
  rcases mem_union.mp hj with p|p
  · have h := (mem_filter.mp (show J ∈ core 0 (M ∪ B) by rw [low]; exact p)).2
    omega
  obtain ⟨I,_,unique⟩ := each J p
  have sub : live (M ∪ B) J ⊆ {I,J} := by
    intro K hk
    obtain ⟨row,s⟩ := hit.mp hk
    rw [mem_insert,mem_singleton]
    rcases mem_union.mp row with q|q
    · exact .inl (unique K ⟨q,⟨s,notBelow q p⟩⟩)
    exact .inr (b K q J p s)
  have size := card_insert_le I ({J} : Log α)
  exact (card_le_card sub).trans (by simpa using size)

end CleanPeaches.Withdrawals
