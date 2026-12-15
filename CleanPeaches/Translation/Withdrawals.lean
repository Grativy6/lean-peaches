module

public import CleanPeaches.Translation.Receipts
import Mathlib.Tactic

/-!
How much information about the grounds for a result must travel when
some of those grounds may be withdrawn? A recorded alternative is a
finite set of requirements. It works when all its requirements survive
and the alternative itself has not been withdrawn by name. A single
alternative per set of requirements is part of this model.
-/
@[expose] public section
namespace CleanPeaches.Withdrawals
open Finset CorpusReceipt
variable {α : Type*} [DecidableEq α]

abbrev Log (α : Type*) := Finset (Finset α)

/-- Recorded alternatives whose requirements are still met. -/
def live (A : Log α) (S : Finset α) : Log α :=
  A.filter fun I => I ⊆ S

/-- The query keeps the requirements in S and withdraws the alternatives D.
Names in D that were never present have no effect. -/
def yes (A : Log α) (S : Finset α) (D : Log α) : Prop :=
  ∃ I ∈ live A S, I ∉ D

/-- Retain alternatives with at most k strictly smaller alternatives.
Each I also counts itself in live A I. -/
def core (k : ℕ) (A : Log α) : Log α :=
  A.filter fun I => (live A I).card ≤ k+1

def same (k : ℕ) (A B : Log α) : Prop :=
  ∀ (S : Finset α) (D : Log α), D.card ≤ k → (yes A S D ↔ yes B S D)

variable {A B D : Log α} {S I : Finset α} {k : ℕ}

theorem hit : I ∈ live A S ↔ I ∈ A ∧ I ⊆ S := mem_filter

theorem yes_iff : yes A S D ↔ ¬ live A S ⊆ D := by
  exact (not_subset).symm

theorem mono {S T : Finset α} (u : A ⊆ B) (v : S ⊆ T) : live A S ⊆ live B T := by
  intro I h
  obtain ⟨a,b⟩ := hit.mp h
  exact hit.mpr ⟨u a,b.trans v⟩

theorem fixed (k : ℕ) (A B : Log α) (S : Finset α) :
    (∀ D : Log α, D.card ≤ k → (yes A S D ↔ yes B S D)) ↔
    live A S = live B S ∨ (k < (live A S).card ∧ k < (live B S).card) := by
  constructor
  · intro eq
    have left (h : (live A S).card ≤ k) : live B S ⊆ live A S := by
      by_contra bad
      exact yes_iff.mp ((eq _ h).mpr (yes_iff.mpr bad)) (Subset.refl _)
    have right (h : (live B S).card ≤ k) : live A S ⊆ live B S := by
      by_contra bad
      exact yes_iff.mp ((eq _ h).mp (yes_iff.mpr bad)) (Subset.refl _)
    by_cases a : (live A S).card ≤ k
    · exact .inl (Subset.antisymm (right ((card_le_card (left a)).trans a)) (left a))
    by_cases b : (live B S).card ≤ k
    · exact (a ((card_le_card (right b)).trans b)).elim
    exact .inr ⟨lt_of_not_ge a,lt_of_not_ge b⟩
  rintro (e|⟨a,b⟩) D bound
  · rw [yes_iff,yes_iff,e]
  rw [yes_iff,yes_iff]
  exact iff_of_true (fun sub => a.not_ge ((card_le_card sub).trans bound))
    (fun sub => b.not_ge ((card_le_card sub).trans bound))

/-- A surviving alternative can always be replaced by a surviving member
of the retained list. The replacement may depend on the withdrawal. -/
theorem enough (bound : D.card ≤ k) : yes (core k A) S D ↔ yes A S D := by
  constructor
  · rintro ⟨I,h,active⟩
    obtain ⟨row,inS⟩ := hit.mp h
    exact ⟨I,hit.mpr ⟨(mem_filter.mp row).1,inS⟩,active⟩
  rintro ⟨I,h,active⟩
  let eligible := live A S \ D
  have nonempty : eligible.Nonempty := ⟨I,mem_sdiff.mpr ⟨h,active⟩⟩
  obtain ⟨J,good,small⟩ := exists_min_image eligible Finset.card nonempty
  obtain ⟨fit,present⟩ := mem_sdiff.mp good
  obtain ⟨inA,inS⟩ := hit.mp fit
  refine ⟨J,hit.mpr ⟨mem_filter.mpr ⟨inA,?_⟩,inS⟩,present⟩
  have sub : live A J ⊆ insert J D := by
    intro K hk
    by_cases gone : K ∈ D
    · exact mem_insert_of_mem gone
    obtain ⟨ka,kj⟩ := hit.mp hk
    have ke : K ∈ eligible := mem_sdiff.mpr ⟨hit.mpr ⟨ka,kj.trans inS⟩,gone⟩
    exact mem_insert.mpr (.inl (eq_of_subset_of_card_le kj (small K ke)))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))

theorem recover (eq : same k A B) : core k A ⊆ core k B := by
  intro I hi
  obtain ⟨old,num⟩ := mem_filter.mp hi
  have existsI : I ∈ live A I := hit.mpr ⟨old,Subset.refl _⟩
  let gone := (live A I).erase I
  have paid : gone.card ≤ k := by unfold gone;rw [card_erase_of_mem existsI];omega
  have ok : yes A I gone := ⟨I,existsI,notMem_erase _ _⟩
  have strongest : ∀ J, yes A J gone → J ⊆ I → I ⊆ J := by
    rintro J ⟨K,h,a⟩ s
    obtain ⟨z,x⟩ := hit.mp h
    have e : K=I := by
      by_contra ne
      exact a (mem_erase.mpr ⟨ne,hit.mpr ⟨z,x.trans s⟩⟩)
    exact e ▸ x
  obtain ⟨J,row,w⟩ := (enough paid).mpr ((eq I gone paid).mp ok)
  obtain ⟨keep,ji⟩ := hit.mp row
  have h : yes B J gone := ⟨J,hit.mpr ⟨(mem_filter.mp keep).1,Subset.refl _⟩,w⟩
  have ij := strongest J ((eq _ gone paid).mpr h) ji
  rwa [Subset.antisymm ij ji]

theorem exact_list : same k A B ↔ core k A = core k B := by
  constructor
  · intro eq
    exact Subset.antisymm (recover eq) (recover fun s d b => (eq s d b).symm)
  intro eq s d b
  rw [← enough b,← enough (A:=B) b,eq]

theorem idempotent (k : ℕ) (A : Log α) : core k (core k A) = core k A :=
  exact_list.mp (fun _ _ bound => enough bound)

theorem reads_all (k : ℕ) :
    Decodes (fun _ : Log α => ())
      (fun A => fun (S : Finset α) (D : {D : Log α // D.card ≤ k}) => yes A S D.val)
      (core k) := by
  apply (decodes_iff ..).mpr
  intro A B _ eq
  funext S D
  exact propext (exact_list.mpr eq S D.val D.property)

end CleanPeaches.Withdrawals
