module

public import CleanPeaches.Translation.Receipts
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
Exact fixed-width side information for the intersection size of two sets.
A is the set of eligible rows. A report may also mark irrelevant positions.
Only the two effective counts are retained. The encoder sees both reports.
-/
@[expose] public section
open Finset CleanPeaches.CorpusReceipt
open scoped Classical

namespace CleanPeaches.OverlapBits

abbrev Pair (α : Type*) := Finset α × Finset α

def lower (n r s : ℕ) := r + s - n
def upper (r s : ℕ) := min r s

/-- Each of the four margins can limit how far the intersection can vary. -/
def choices (n r s : ℕ) := min (min r s) (min (n - r) (n - s)) + 1
def price (n r s : ℕ) := Nat.clog 2 (choices n r s)

variable {α : Type*} [DecidableEq α] {A S T : Finset α} {r s k : ℕ}

def totals (A : Finset α) (w : Pair α) := (#(A ∩ w.1), #(A ∩ w.2))
def common (A : Finset α) (w : Pair α) := #((A ∩ w.1) ∩ (A ∩ w.2))

/-- For fixed first set S, take k members from S and s-k from its complement in A. -/
theorem realize (hS : S ⊆ A) (lo : lower #A #S s ≤ k) (hi : k ≤ upper #S s) :
    ∃ T ⊆ A, #T = s ∧ #(S ∩ T) = k := by
  unfold lower at lo
  unfold upper at hi
  obtain ⟨I, hI, cI⟩ := exists_subset_card_eq (show k ≤ #S by omega)
  obtain ⟨J, hJ, cJ⟩ := exists_subset_card_eq
    (show s - k ≤ #(A \ S) by rw [card_sdiff_of_subset hS]; omega)
  have sep : Disjoint I J := disjoint_left.mpr fun x hx hy ↦ (mem_sdiff.mp (hJ hy)).2 (hI hx)
  have cut : S ∩ (I ∪ J) = I := by
    ext x
    simp only [mem_inter, mem_union]
    exact ⟨fun h ↦ h.2.resolve_right (fun hj ↦ (mem_sdiff.mp (hJ hj)).2 h.1),
      fun hx ↦ ⟨hI hx, Or.inl hx⟩⟩
  refine ⟨I ∪ J, union_subset (hI.trans hS) (hJ.trans sdiff_subset), ?_, by rw [cut, cI]⟩
  rw [card_union_of_disjoint sep, cI, cJ]
  omega

theorem bounds (hS : S ⊆ A) (hT : T ⊆ A) :
    lower #A #S #T ≤ #(S ∩ T) ∧ #(S ∩ T) ≤ upper #S #T := by
  have h := card_le_card (union_subset hS hT)
  have c := card_union_add_card_inter S T
  exact ⟨by unfold lower; omega, le_min (card_le_card inter_subset_left)
    (card_le_card inter_subset_right)⟩

/-- An actual fixed-width code. Forced overlap need not be sent. -/
def offset (A : Finset α) (w : Pair α) :=
  common A w - lower #A (totals A w).1 (totals A w).2

theorem offset_correct (A : Finset α) (w : Pair α) :
    let c := totals A w
    offset A w < choices #A c.1 c.2 ∧ lower #A c.1 c.2 + offset A w = common A w := by
  have h := bounds (A := A) (S := A ∩ w.1) (T := A ∩ w.2) inter_subset_left inter_subset_left
  have hr : #(A ∩ w.1) ≤ #A := card_le_card inter_subset_left
  have hs : #(A ∩ w.2) ≤ #A := card_le_card inter_subset_left
  simp only [offset, totals, common, choices, lower, upper] at *
  omega

variable [Fintype α]

/-- Sharp bounds and no gaps. Every value is realized by a pair of actual reports. -/
theorem possible (hr : r ≤ #A) (hs : s ≤ #A) :
    answers (totals A) (common A) (r, s) = Icc (lower #A r s) (upper r s) := by
  ext z
  rw [mem_answers, mem_Icc]
  constructor
  · rintro ⟨⟨S,T⟩, h, rfl⟩
    simp only [totals, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact bounds (A := A) (S := A ∩ S) (T := A ∩ T) inter_subset_left inter_subset_left
  · rintro ⟨lo, hi⟩
    obtain ⟨S,hS,rfl⟩ := exists_subset_card_eq hr
    obtain ⟨T,hT,cT,c⟩ := realize hS lo hi
    have eS : A ∩ S = S := by ext; simp; grind
    have eT : A ∩ T = T := by ext; simp; grind
    exact ⟨(S,T), by simp only [totals,eS,eT,cT], by simp only [common,eS,eT,c]⟩

theorem answer_count (hr : r ≤ #A) (hs : s ≤ #A) :
    #(answers (totals A) (common A) (r, s)) = choices #A r s := by
  rw [possible hr hs, Nat.card_Icc]
  unfold lower upper choices
  omega

/-- At one specified observation y the tag is the only further input to a reader. -/
def fitsAt {X Y Z : Type*} (f : X → Y) (g : X → Z) (y : Y) (b : ℕ) : Prop :=
  ∃ tag : {x : X // f x = y} → Fin (2 ^ b),
    Decodes (fun _ ↦ ()) (fun x ↦ g x.val) tag

theorem local_price {X Y Z : Type*} [Fintype X] (f : X → Y) (g : X → Z) (y : Y) (b : ℕ) :
    fitsAt f g y b ↔ Nat.clog 2 #(answers f g y) ≤ b := by
  let Xy := {x : X // f x = y}
  have eq : answers (fun _ : Xy ↦ ()) (fun x ↦ g x.val) () = answers f g y := by
    ext z
    rw [mem_answers, mem_answers]
    exact ⟨fun ⟨x, _, hx⟩ ↦ ⟨x.val, x.property, hx⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨⟨x,hx⟩, rfl, h⟩⟩
  unfold fitsAt
  rw [alphabet_iff, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  simp only [Fintype.card_fin, eq, forall_const, Xy]

theorem exact_bits (hr : r ≤ #A) (hs : s ≤ #A) (b : ℕ) :
    fitsAt (totals A) (common A) (r,s) b ↔ price #A r s ≤ b := by
  rw [local_price, answer_count hr hs, price]

/-- The worst reading occurs when each report removes half the eligible rows, rounded down. -/
theorem worst_alphabet (A : Finset α) :
    maxAnswers (totals A) (common A) = #A / 2 + 1 := by
  apply le_antisymm
  · unfold maxAnswers
    apply Finset.sup_le
    intro w _
    have hr : #(A ∩ w.1) ≤ #A := card_le_card inter_subset_left
    have hs : #(A ∩ w.2) ≤ #A := card_le_card inter_subset_left
    rw [totals, answer_count hr hs]
    unfold choices
    omega
  · have h := (maxAnswers_le_iff (totals A) (common A) _).mp le_rfl (#A / 2, #A / 2)
    have hh : #A / 2 ≤ #A := by omega
    rw [answer_count hh hh] at h
    unfold choices at h
    omega

theorem uniform_bits (A : Finset α) (b : ℕ) :
    (∃ tag : Pair α → Fin (2^b), Decodes (totals A) (common A) tag) ↔
      Nat.clog 2 (#A / 2 + 1) ≤ b := by
  rw [bits_iff, worst_alphabet]

end CleanPeaches.OverlapBits
