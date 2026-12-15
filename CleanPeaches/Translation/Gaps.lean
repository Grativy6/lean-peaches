module
public import CleanPeaches.Translation.Withdrawals
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-!
One fixed family of sufficient alternatives, shared by all readers.
Each alternative is a finite set of facts. Incoming facts add to the
available set and never revoke or change earlier evidence.

A gap is the outstanding part of one alternative. Discard supersets of
other gaps. With the original alternatives known it is even enough to
send the union of these minimal gaps. We characterize exactly which
future answers this preserves, and how independent copies can be joined.
-/
@[expose] public section
namespace CleanPeaches.Gaps

open Finset Withdrawals CorpusReceipt
variable {α : Type*} [DecidableEq α]

def ready (A : Log α) (S : Finset α) := ∃ I ∈ A, I ⊆ S
def outstanding (A : Log α) (S : Finset α) := A.image fun I => I \ S
def gaps (A : Log α) (S : Finset α) := core 0 (outstanding A S)
def needed (A : Log α) (S : Finset α) := (gaps A S).biUnion id
def future (A : Log α) (S T : Finset α) := ready A (S ∪ T)

variable {A : Log α} {S T V : Finset α}

theorem without_loss : ready A S ↔ yes A S ∅ := by
  constructor
  · rintro ⟨I,h,s⟩
    exact ⟨I,hit.mpr ⟨h,s⟩,notMem_empty _⟩
  rintro ⟨I,h,_⟩
  exact ⟨I,(hit.mp h).1,(hit.mp h).2⟩

theorem reduce (A : Log α) (T : Finset α) :
    ready (core 0 A) T ↔ ready A T := by
  rw [without_loss,without_loss]
  exact enough (by simp)

/-- A yes with no extra evidence is represented by the empty gap.
An empty family of alternatives instead has no route to yes. -/
theorem respond (A : Log α) (S T : Finset α) :
    ready (gaps A S) T ↔ future A S T := by
  rw [gaps,reduce]
  constructor
  · rintro ⟨J,h,s⟩
    obtain ⟨I,m,rfl⟩ := mem_image.mp h
    refine ⟨I,m,?_⟩
    intro x hx
    by_cases present : x ∈ S
    · exact mem_union_left _ present
    exact mem_union_right _ (s (mem_sdiff.mpr ⟨hx,present⟩))
  rintro ⟨I,m,s⟩
  refine ⟨I \ S,mem_image_of_mem _ m,?_⟩
  intro x hx
  obtain ⟨xi,absent⟩ := mem_sdiff.mp hx
  exact (mem_union.mp (s xi)).resolve_left absent

theorem missing (A : Log α) (S : Finset α) : Disjoint (needed A S) S := by
  apply disjoint_left.mpr
  intro x hx present
  obtain ⟨J,h,j⟩ := mem_biUnion.mp hx
  have m := (mem_filter.mp h).1
  obtain ⟨I,_,rfl⟩ := mem_image.mp m
  exact (mem_sdiff.mp j).2 present

theorem by_mask (A : Log α) (S T : Finset α) :
    future A S T ↔ ∃ I ∈ A, I ∩ needed A S ⊆ T := by
  constructor
  · rintro ⟨I,h,s⟩
    refine ⟨I,h,?_⟩
    intro x hx
    obtain ⟨i,n⟩ := mem_inter.mp hx
    exact (mem_union.mp (s i)).resolve_left (disjoint_left.mp (missing A S) n)
  rintro ⟨I,h,s⟩
  have first : ready (outstanding A S) (I \ S) := ⟨_,mem_image_of_mem _ h,Subset.refl _⟩
  obtain ⟨J,mem,sub⟩ := (reduce _ _).mpr first
  apply (respond A S T).mp
  refine ⟨J,mem,?_⟩
  intro x hx
  exact s (mem_inter.mpr ⟨(mem_sdiff.mp (sub hx)).1,mem_biUnion.mpr ⟨J,mem,hx⟩⟩)

theorem exact_gaps (A : Log α) (S T : Finset α) :
    gaps A S = gaps A T ↔ future A S = future A T := by
  constructor
  · intro e
    funext V
    exact propext (by rw [←respond,←respond A T,e])
  intro e
  apply exact_list.mp
  intro W D h
  have z := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  subst D
  rw [←without_loss,←without_loss,←reduce (outstanding A S),←reduce (outstanding A T)]
  change ready (gaps A S) W ↔ ready (gaps A T) W
  rw [respond,respond,e]

theorem exact_needed (A : Log α) (S T : Finset α) :
    needed A S = needed A T ↔ future A S = future A T := by
  constructor
  · intro e
    funext V
    exact propext (by rw [by_mask,by_mask A T,e])
  intro e
  rw [needed,needed,(exact_gaps A S T).mpr e]

theorem receipt (A : Log α) : Decodes (fun _ => ()) (future A) (needed A) := by
  apply (decodes_iff ..).mpr
  exact fun S T _ e => (exact_needed A S T).mp e

/-- Any adequate receipt must preserve these distinctions. -/
theorem necessary {R : Type*} {tag : Finset α → R}
    (ok : Decodes (fun _ => ()) (future A) tag) (same : tag S = tag T) :
    needed A S = needed A T :=
  (exact_needed A S T).mpr ((decodes_iff ..).mp ok _ _ rfl same)

end CleanPeaches.Gaps
