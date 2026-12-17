import New.UpperBound.Divisibility.JetExponent
import New.Reduction.Data.Sizes
import CleanPeaches.Translation.OverlapBits
import Mathlib.Tactic

/-! Apply the finite receipt theorem to the actual two remaining-box readings. -/
open Finset New CleanPeaches.CorpusReceipt CleanPeaches.OverlapBits
open scoped Classical

namespace CleanPeaches.OverlapDiagram

variable {P : Parameters} (D : Data P) (j : ℕ)

noncomputable def remaining (S : Finset D.Φ) : ℝ :=
  boxes (eraseHeightOne D.columnCount S) (D.n (j + 1))

noncomputable def reports (w : Pair D.Φ) :=
  (remaining D j w.1, remaining D j w.2)

noncomputable def joint (w : Pair D.Φ) := remaining D j (w.1 ∪ w.2)

/-- Each erased long row costs a boxes. Marks outside the a-places cost nothing. -/
theorem loss (S : Finset D.Φ) :
    (boxes D.columnCount (D.n (j + 1)) : ℝ) - remaining D j S = #(D.aPlaces ∩ S) * D.a :=
  Data.boxes_sub_boxes_eraseHeightOne (D := D) (j := j) S

/-- Add back the boxes charged by both reports. This uses the pinned edition's
single-erasure theorem and finite inclusion-exclusion. -/
theorem union_formula (p : Pair D.Φ) :
    joint D j p = remaining D j p.1 + remaining D j p.2 -
      (boxes D.columnCount (D.n (j + 1)) : ℝ) + common D.aPlaces p * D.a := by
  have hu := loss D j (p.1 ∪ p.2)
  rw [inter_union_distrib_left] at hu
  have h := card_union_add_card_inter (D.aPlaces ∩ p.1) (D.aPlaces ∩ p.2)
  have hc := congrArg (fun n : ℕ ↦ (n : ℝ) * D.a) h
  simp only [Nat.cast_add, add_mul] at hc
  unfold joint common
  linarith only [hu, hc, loss D j p.1, loss D j p.2]

/-- Positive row length makes an exact remaining-box reading equivalent to a row count. -/
theorem same_count (S T : Finset D.Φ) :
    remaining D j S = remaining D j T ↔ #(D.aPlaces ∩ S) = #(D.aPlaces ∩ T) := by
  have ha := (Data.HasLogBound.pos D : 0 < (D.a : ℝ))
  constructor
  · intro h
    have hs := loss D j S
    rw [h, loss D j T] at hs
    exact_mod_cast (mul_right_cancel₀ ha.ne' hs.symm)
  · intro h
    have hs := loss D j S
    rw [h, ← loss D j T] at hs
    linarith only [hs]

theorem same_reports (p q : Pair D.Φ) :
    reports D j p = reports D j q ↔ totals D.aPlaces p = totals D.aPlaces q := by
  simp only [reports, totals, Prod.mk.injEq, same_count]

theorem same_joint {p q : Pair D.Φ} (h : reports D j p = reports D j q) :
    joint D j p = joint D j q ↔ common D.aPlaces p = common D.aPlaces q := by
  have e := Prod.mk.inj h
  rw [union_formula, union_formula, e.1, e.2, add_right_inj]
  have ha := (Data.HasLogBound.pos D : 0 < (D.a : ℝ))
  rw [mul_left_inj' ha.ne', Nat.cast_inj]

theorem exact_overlap_bits (p : Pair D.Φ) (b : ℕ) :
    fitsAt (reports D j) (common D.aPlaces) (reports D j p) b ↔
      price #D.aPlaces (totals D.aPlaces p).1 (totals D.aPlaces p).2 ≤ b := by
  have eq : answers (reports D j) (common D.aPlaces) (reports D j p) =
      answers (totals D.aPlaces) (common D.aPlaces) (totals D.aPlaces p) := by
    ext k
    simp only [mem_answers, same_reports]
  rw [local_price, eq]
  have hr : #(D.aPlaces ∩ p.1) ≤ #D.aPlaces := card_le_card inter_subset_left
  have hs : #(D.aPlaces ∩ p.2) ≤ #D.aPlaces := card_le_card inter_subset_left
  change Nat.clog 2 #(answers (totals D.aPlaces) (common D.aPlaces)
    (#(D.aPlaces ∩ p.1), #(D.aPlaces ∩ p.2))) ≤ b ↔ _
  rw [answer_count hr hs, price]
  rfl

/-- No change of price if the receiver asks for the combined box count instead. -/
theorem exact_joint_bits (p : Pair D.Φ) (b : ℕ) :
    fitsAt (reports D j) (joint D j) (reports D j p) b ↔
      price #D.aPlaces (totals D.aPlaces p).1 (totals D.aPlaces p).2 ≤ b := by
  rw [← exact_overlap_bits D j p b]
  unfold fitsAt
  apply exists_congr
  intro tag
  rw [decodes_iff, decodes_iff]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  rw [same_joint D j (u.property.trans v.property.symm)]

/-- If one width must work for all readings, the half-filled case is worst. -/
theorem fixed_budget (b : ℕ) :
    (∃ tag : Pair D.Φ → Fin (2^b), Decodes (reports D j) (joint D j) tag) ↔
      Nat.clog 2 (#D.aPlaces / 2 + 1) ≤ b := by
  rw [← uniform_bits D.aPlaces b]
  apply exists_congr
  intro tag
  rw [decodes_iff, decodes_iff]
  constructor
  · intro h p q he ht
    have e := (same_reports D j p q).mpr he
    exact (same_joint D j e).mp (h p q e ht)
  · intro h p q he ht
    exact (same_joint D j he).mpr (h p q ((same_reports D j p q).mp he) ht)

end CleanPeaches.OverlapDiagram
