module

public import CleanPeaches.Translation.Coverage
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Count the smallest possible message alphabet, conditional on both
parties knowing that the starting log is a nonempty subset of U. -/
@[expose] public section
namespace CleanPeaches.Withdrawals
open Finset CorpusReceipt
variable {α : Type*} [DecidableEq α]

def logs (U : Log α) := U.powerset.erase ∅
def lists (U : Log α) (k : ℕ) := (logs U).filter (fun A => core k A = A)

def profile (U : Log α) (allowed : Finset α → Prop) (k : ℕ)
    (a : ↥(logs U)) (s : {s // allowed s}) (D : {D : Log α // D.card ≤ k}) :=
  yes a.val s.val D.val

theorem original {U : Log α} {A : Log α} :
    A ∈ logs U ↔ A.Nonempty ∧ A ⊆ U := by
  rw [logs,mem_erase,mem_powerset]
  constructor
  · rintro ⟨ne,sub⟩
    exact ⟨by
      by_contra none
      exact ne (eq_empty_of_forall_notMem (fun x hx => none ⟨x,hx⟩)),sub⟩
  rintro ⟨⟨x,hx⟩,sub⟩
  exact ⟨fun h => by rw [h] at hx; exact notMem_empty _ hx,sub⟩

theorem criterion (A : Log α) (k : ℕ) :
    core k A = A ↔ ∀ I ∈ A, (live A I).card ≤ k+1 := by
  rw [core,filter_eq_self]

theorem usable {U : Log α} {A : Log α} (k : ℕ) (ha : A ∈ logs U) :
    core k A ∈ lists U k := by
  obtain ⟨⟨I,m⟩,sub⟩ := original.mp ha
  have pass : yes A I ∅ := ⟨I,hit.mpr ⟨m,Subset.refl _⟩,notMem_empty _⟩
  obtain ⟨J,liveJ,_⟩ := (enough (k:=k) (by simp)).mpr pass
  have coreA : core k A ⊆ A := filter_subset _ _
  exact mem_filter.mpr ⟨original.mpr ⟨⟨J,(hit.mp liveJ).1⟩,coreA.trans sub⟩,idempotent ..⟩

theorem profile_eq {U : Log α} {allowed : Finset α → Prop} {k : ℕ}
    (sufficient : recovers U allowed k) (a b : ↥(logs U)) :
    profile U allowed k a = profile U allowed k b ↔ core k a.val = core k b.val := by
  constructor
  · intro eq
    obtain ⟨p,q⟩ := original.mp a.property
    obtain ⟨r,s⟩ := original.mp b.property
    apply exact_list.mp
    apply sufficient _ _ p r q s
    intro S permit D bound
    exact Iff.of_eq (congrFun (congrFun eq ⟨S,permit⟩) ⟨D,bound⟩)
  intro eq
  funext S D
  exact propext (exact_list.mpr eq S.val D.val D.property)

/-- Exactly one possible future answer pattern per nonempty fixed list. -/
theorem alphabet {U : Log α} {allowed : Finset α → Prop} {k : ℕ}
    (sufficient : recovers U allowed k) (A : Type*) [Fintype A] :
    (∃ r : ↥(logs U) → A, Decodes (fun _ => ()) (profile U allowed k) r) ↔
      (lists U k).card ≤ Fintype.card A := by
  classical
  let input (x : ↥(lists U k)) : ↥(logs U) := ⟨x.val,(mem_filter.mp x.property).1⟩
  have fixed (x : ↥(lists U k)) : core k (input x).val = x.val := (mem_filter.mp x.property).2
  constructor
  · rintro ⟨r,proof⟩
    have inj : Function.Injective (fun x => r (input x)) := by
      intro x y h
      have eq := (profile_eq sufficient _ _).mp
        ((decodes_iff ..).mp proof (input x) (input y) rfl h)
      rw [fixed x,fixed y] at eq
      exact Subtype.ext eq
    simpa using Fintype.card_le_of_injective _ inj
  intro h
  let put : ↥(lists U k) ↪ A :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h))
  let tag (x : ↥(logs U)) : ↥(lists U k) := ⟨core k x.val,usable k x.property⟩
  refine ⟨fun a => put (tag a),(decodes_iff ..).mpr ?_⟩
  intro a b _ eq
  exact (profile_eq sufficient a b).mpr (congrArg Subtype.val (put.injective eq))

theorem bit_price {U : Log α} {allowed : Finset α → Prop} {k : ℕ}
    (sufficient : recovers U allowed k) (bits : ℕ) :
    (∃ r : ↥(logs U) → Fin (2^bits),
      Decodes (fun _ => ()) (profile U allowed k) r) ↔
    Nat.clog 2 (lists U k).card ≤ bits := by
  rw [alphabet sufficient,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Fintype.card_fin]

end CleanPeaches.Withdrawals
