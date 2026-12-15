module
public import CleanPeaches.Translation.Withdrawals
import Mathlib.Tactic

/-! Which allowed requirement checks are enough to recover every decision
after k named withdrawals? The criterion depends only on the universe
of possible alternatives, not on the particular log to be sent. -/
@[expose] public section
namespace CleanPeaches.Withdrawals
open Finset
variable {α : Type*} [DecidableEq α]

def agreeOn (allowed : Finset α → Prop) (k : ℕ) (A B : Log α) :=
  ∀ S, allowed S → ∀ D : Log α, D.card ≤ k → (yes A S D ↔ yes B S D)

def recovers (U : Log α) (allowed : Finset α → Prop) (k : ℕ) :=
  ∀ A B : Log α, A.Nonempty → B.Nonempty → A ⊆ U → B ⊆ U →
    agreeOn allowed k A B → same k A B

def covers (U : Log α) (allowed : Finset α → Prop) (k : ℕ) :=
  ∀ I ∈ U, ∃ S, allowed S ∧ I ⊆ S ∧
    (live U S).card ≤ max (live U I).card (k+1)

variable {U A B : Log α} {allowed : Finset α → Prop} {k : ℕ}

theorem test_subset (supply : covers U allowed k)
    (a : A ⊆ U) (b : B ⊆ U) (eq : agreeOn allowed k A B)
    {T : Finset α} (few : (live A T).card ≤ k) : live B T ⊆ live A T := by
  intro I hi
  obtain ⟨bi,it⟩ := hit.mp hi
  obtain ⟨S,permit,inc,small⟩ := supply I (b bi)
  have mem : I ∈ live B S := hit.mpr ⟨bi,inc⟩
  by_cases ai : I ∈ A
  · exact hit.mpr ⟨ai,it⟩
  have scarce : (live A S).card ≤ k := by
    have sameSlot := mono (Subset.refl U) inc
    by_cases equal : live U I = live U S
    · have inside : live A S ⊆ live A T := by
        intro J h
        have ok : J ∈ live U I := equal.symm ▸ mono a (Subset.refl S) h
        exact hit.mpr ⟨(hit.mp h).1,(hit.mp ok).2.trans it⟩
      exact (card_le_card inside).trans few
    have less := card_lt_card (show live U I ⊂ live U S from
      ⟨sameSlot,fun h => equal (Subset.antisymm sameSlot h)⟩)
    have strict := card_lt_card (show live A S ⊂ live U S from
      ⟨mono a (Subset.refl S),fun h => ai (hit.mp (h (hit.mpr ⟨b bi,inc⟩))).1⟩)
    omega
  have e := (fixed k A B S).mp (eq S permit)
  rcases e with e|large
  · rw [←e] at mem
    exact hit.mpr ⟨(hit.mp mem).1,it⟩
  exact (large.1.not_ge scarce).elim

theorem sufficient (c : covers U allowed k) : recovers U allowed k := by
  intro A B _ _ a b eq T D lim
  rw [yes_iff,yes_iff]
  have rev : agreeOn allowed k B A := fun S h d p => (eq S h d p).symm
  exact ⟨fun h bad => h ((test_subset c b a rev ((card_le_card bad).trans lim)).trans bad),
         fun h bad => h ((test_subset c a b eq ((card_le_card bad).trans lim)).trans bad)⟩

/-- With no suitable check for I, two nonempty logs differing only by I
can agree on all permitted requests. -/
theorem obstruction {I : Finset α} (ui : I ∈ U)
    (someCheck : ∃ S, allowed S ∧ I ⊆ S)
    (miss : ∀ S, allowed S → I ⊆ S →
      max (live U I).card (k+1) < (live U S).card) :
    ∃ A : Log α, A.Nonempty ∧ A ⊆ U ∧ I ∉ A ∧
      agreeOn allowed k A (insert I A) ∧ ¬ same k A (insert I A) := by
  let V := live U I
  have vi : I ∈ V := hit.mpr ⟨ui,Subset.refl _⟩
  obtain ⟨Z,z,num⟩ := exists_subset_card_eq
    (show min k (V.erase I).card ≤ (V.erase I).card from min_le_right _ _)
  have zv : Z ⊆ V := z.trans (erase_subset _ _)
  have zi : I ∉ Z := fun h => notMem_erase _ _ (z h)
  rw [card_erase_of_mem vi] at num
  let A := (U \ V) ∪ Z
  have sub : A ⊆ U := union_subset sdiff_subset
    (zv.trans (show V ⊆ U from filter_subset _ _))
  have gone : I ∉ A := by
    intro h
    rcases mem_union.mp h with m|m
    · exact (mem_sdiff.mp m).2 vi
    exact zi m
  have large (S : Finset α) (per : allowed S) (incl : I ⊆ S) :
      k < (live A S).card := by
    have inc : V ⊆ live U S := mono (Subset.refl _) incl
    have inside : (live U S \ V) ∪ Z ⊆ live A S := by
      intro J h
      rcases mem_union.mp h with old|kept
      · obtain ⟨m,v⟩ := mem_sdiff.mp old
        exact hit.mpr ⟨mem_union.mpr (.inl (mem_sdiff.mpr ⟨(hit.mp m).1,v⟩)),(hit.mp m).2⟩
      exact hit.mpr ⟨mem_union.mpr (.inr kept),(hit.mp (inc (zv kept))).2⟩
    have dis : Disjoint (live U S \ V) Z :=
      disjoint_left.mpr fun _ h q => (mem_sdiff.mp h).2 (zv q)
    have bound := card_le_card inside
    rw [card_union_of_disjoint dis,card_sdiff_of_subset inc] at bound
    have m : max V.card (k+1) < (live U S).card := miss S per incl
    omega
  refine ⟨A,?_,sub,gone,?_,?_⟩
  · obtain ⟨S,p,h⟩ := someCheck
    have lb := (large S p h).trans_le (card_le_card (show live A S ⊆ A from filter_subset _ _))
    exact card_pos.mp (by omega)
  · intro S p
    apply (fixed k _ _ S).mpr
    by_cases present : I ⊆ S
    · have a := large S p present
      exact .inr ⟨a,a.trans_le (card_le_card (mono (subset_insert _ _) (Subset.refl _)))⟩
    left
    exact Subset.antisymm (mono (subset_insert _ _) (Subset.refl _)) (by
      intro J h
      obtain ⟨m,q⟩ := hit.mp h
      obtain e|a := mem_insert.mp m
      · subst J;exact (present q).elim
      exact hit.mpr ⟨a,q⟩)
  intro eq
  have pass : yes (insert I A) I Z := ⟨I,hit.mpr ⟨mem_insert_self _ _,Subset.refl _⟩,zi⟩
  obtain ⟨J,h,missing⟩ := (eq I Z (by omega)).mpr pass
  obtain ⟨j,s⟩ := hit.mp h
  rcases mem_union.mp j with j|kept
  · obtain ⟨known,no⟩ := mem_sdiff.mp j
    exact no (hit.mpr ⟨known,s⟩)
  exact missing kept

theorem recovers_iff (available : ∀ I ∈ U, ∃ S, allowed S ∧ I ⊆ S) :
    recovers U allowed k ↔ covers U allowed k := by
  refine ⟨?_,sufficient⟩
  intro determined I h
  by_contra! miss
  obtain ⟨A,ne,sub,_,sameHere,diff⟩ := obstruction h (available I h) miss
  exact diff (determined A _ ne (insert_nonempty _ _) sub (insert_subset h sub) sameHere)

end CleanPeaches.Withdrawals
