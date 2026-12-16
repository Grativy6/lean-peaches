import Skeleton

/-! The two-spare failure is unique, even for arbitrary real weights.
For less than two further spacings, every subset retains the same rank. -/
namespace BinarySlices
open Finset

variable {V : Type} {S : Finset V} {w : V → ℝ} {d : ℝ}

/-- The reference weights follow the increasing rank of the given
weights. This definition does not assume the answer to the problem. -/
noncomputable def reference (w : V → ℝ) (S : Finset V) (d : ℝ) (i : V) :=
  edge (smaller w S i).card * d

noncomputable def drift (w : V → ℝ) (S : Finset V) (d : ℝ) (A : Finset V) :=
  mass w A - mass (reference w S d) A

theorem Spread.translated [DecidableEq V] (h : Spread w S d) (three : 3 ≤ S.card)
    (cap : mass w S < ((2:ℝ)^S.card+3)*d) {A : Finset V} (a : A ⊆ S) :
    mass (reference w S d) A = (slot w S A : ℝ)*d := by
  rw [← h.sum_slot three cap a]
  exact sum_congr rfl fun i hi => (h.identify three cap (a hi)).symm

theorem stable_order (three : 3 ≤ S.card) (non : ∀ i ∈ S, 0 ≤ w i) (pos : 0 < d)
    (spaced : apart w S d) (broken : ¬dominates w S d)
    (cap : mass w S < ((2:ℝ)^S.card+3)*d) :
    ∀ A ⊆ S, ∀ B ⊆ S, mass w A < mass w B →
    mass (reference w S d) A + d ≤ mass (reference w S d) B ∧
      drift w S d A ≤ drift w S d B := by
  classical
  have h : Spread w S d := ⟨by omega,pos,spaced,
    min_at_failure non pos spaced cap broken⟩
  intro A a B b lt
  have inc := h.same_order three cap a b lt
  rw [h.sum_slot three cap a,h.sum_slot three cap b] at inc
  unfold drift
  rw [h.translated three cap a,h.translated three cap b]
  exact ⟨inc,h.extra_mono a b lt.le⟩

theorem stability (three : 3 ≤ S.card) (non : ∀ i ∈ S, 0 ≤ w i) (pos : 0 < d)
    (spaced : apart w S d) (broken : ¬dominates w S d)
    (cap : mass w S < ((2:ℝ)^S.card+3)*d) :
    ∀ A ⊆ S, 0 ≤ drift w S d A ∧
      drift w S d A ≤ mass w S - ((2:ℝ)^S.card+1)*d := by
  classical
  have h : Spread w S d := ⟨by omega,pos,spaced,
    min_at_failure non pos spaced cap broken⟩
  intro A a
  unfold drift
  rw [h.translated three cap a]
  exact h.between a

/-- At the exact boundary, relabeling is the only freedom if dominance fails. -/
theorem unique_edge (three : 3 ≤ S.card) (non : ∀ i ∈ S, 0 ≤ w i) (pos : 0 < d)
    (spaced : apart w S d) (cap : mass w S = ((2:ℝ)^S.card+1)*d)
    (broken : ¬dominates w S d) : edgeProfile w S d := by
  intro i hi
  have info := stability three non pos spaced broken (by linarith)
    {i} (singleton_subset_iff.mpr hi)
  simp only [drift,mass,sum_singleton,reference] at info
  unfold mass at cap
  linarith [info.1,info.2]

#print axioms unique_edge
#print axioms stability
#print axioms stable_order
end BinarySlices
