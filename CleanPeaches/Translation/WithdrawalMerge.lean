module
public import CleanPeaches.Translation.Withdrawals
import Mathlib.Tactic

/-! Union of logs in a shared vocabulary, permanent loss of links, and
spending a named withdrawal. Inputs about different records or clocks
do not acquire a common interpretation from these equations. -/
@[expose] public section
namespace CleanPeaches.Withdrawals
open Finset
variable {α : Type*} [DecidableEq α] {A B C D : Log α} {j k : ℕ} {S : Finset α}

theorem yes_union (A B : Log α) (S : Finset α) (D : Log α) :
    yes (A ∪ B) S D ↔ yes A S D ∨ yes B S D := by
  constructor
  · rintro ⟨I,h,active⟩
    obtain ⟨u,s⟩ := hit.mp h
    exact (mem_union.mp u).imp (fun a => ⟨I,hit.mpr ⟨a,s⟩,active⟩)
      (fun b => ⟨I,hit.mpr ⟨b,s⟩,active⟩)
  rintro (⟨I,h,v⟩|⟨I,h,v⟩)
  · exact ⟨I,mono subset_union_left (Subset.refl _) h,v⟩
  exact ⟨I,mono subset_union_right (Subset.refl _) h,v⟩

/-- Merging two compressed lists costs no extra withdrawal capacity. -/
theorem combine (k : ℕ) (A B : Log α) :
    core k (core k A ∪ core k B) = core k (A ∪ B) := by
  apply exact_list.mp
  intro S D bound
  rw [yes_union,yes_union,enough bound,enough bound]

theorem combine_left (k : ℕ) (A B : Log α) :
    core k (core k A ∪ B) = core k (A ∪ B) := by
  apply exact_list.mp
  intro S D bound
  rw [yes_union,yes_union,enough bound]

def merge (k : ℕ) (A B : Log α) := core k (A ∪ B)

theorem merge_assoc (k : ℕ) (A B C : Log α) :
    merge k (merge k A B) C = merge k A (merge k B C) := by
  unfold merge
  rw [combine_left,union_comm A (core k (B ∪ C)),combine_left,union_comm (B ∪ C) A,union_assoc]

theorem merge_comm (k : ℕ) (A B : Log α) : merge k A B = merge k B A := by
  rw [merge,merge,union_comm]

theorem merge_self (k : ℕ) (A : Log α) : merge k A A = core k A := by
  simp [merge]

/-- Every subset of an eligible alternative remains eligible. -/
theorem lose_links (k : ℕ) (A : Log α) (S : Finset α) :
    live (core k A) S = core k (live A S) := by
  ext I
  simp only [core,hit,mem_filter]
  by_cases sub : I ⊆ S
  · have eq : live (live A S) I = live A I := by
      ext J
      simp only [hit]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans sub⟩,h.2⟩⟩
    simp [eq,sub]
  simp [sub]

theorem after (A D E : Log α) (S : Finset α) :
    yes (A \ D) S E ↔ yes A S (D ∪ E) := by
  simp only [yes,hit,mem_sdiff,mem_union,not_or]
  exact exists_congr (fun _ => by tauto)

/-- Withdrawals already made consume part of the original guarantee. -/
theorem remaining (paid : D.card + j ≤ k) :
    core j (core k A \ D) = core j (A \ D) := by
  apply exact_list.mp
  intro s e h
  have room : (D ∪ e).card ≤ k :=
    (card_union_le D e).trans ((Nat.add_le_add_left h _).trans paid)
  rw [after,after,enough room]

/-- These two logs cannot be told apart with a single named withdrawal.
Two withdrawals distinguish them. -/
def small : Log ℕ := {{1},{1,2}}
def more : Log ℕ := {{1},{1,2},{1,2,3}}
theorem same_one : core 1 small = core 1 more := by decide +kernel
theorem not_two : core 2 small ≠ core 2 more := by decide +kernel

end CleanPeaches.Withdrawals
