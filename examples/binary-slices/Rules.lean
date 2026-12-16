import Boundary

/-! Name the weights in increasing order. A weight's displacement
cannot move independently of all the earlier displacements. -/
namespace BinarySlices
open Finset

variable {w : ℕ → ℝ} {d : ℝ} {n i : ℕ}

structure Failure (w : ℕ → ℝ) (n : ℕ) (d : ℝ) : Prop where
  three : 3 ≤ n
  sorted : StrictMonoOn w (range n)
  non : ∀ i ∈ range n, 0 ≤ w i
  pos : 0 < d
  gap : apart w (range n) d
  fail : ¬dominates w (range n) d
  cap : mass w (range n) < ((2:ℝ)^n+3)*d

noncomputable def increase (w : ℕ → ℝ) (d : ℝ) (i : ℕ) := w i - edge i*d

theorem Failure.rank (h : Failure w n d) (hi : i ∈ range n) :
    smaller w (range n) i = range i := by
  ext j
  simp only [smaller,mem_filter,mem_range]
  constructor
  · rintro ⟨mem,lt⟩
    exact (h.sorted.lt_iff_lt (mem_range.mpr mem) hi).mp lt
  intro lt
  have mem := lt.trans (mem_range.mp hi)
  exact ⟨mem,h.sorted (mem_range.mpr mem) hi lt⟩

theorem Failure.shifted_mass (h : Failure w n d) {A : Finset ℕ} (sub : A ⊆ range n) :
    mass (reference w (range n) d) A = mass edge A * d := by
  unfold mass
  rw [sum_mul]
  exact sum_congr rfl fun j hj => by rw [reference,h.rank (sub hj),card_range]

theorem Failure.shifted_drift (h : Failure w n d) {A : Finset ℕ} (sub : A ⊆ range n) :
    drift w (range n) d A = mass (increase w d) A := by
  rw [drift,h.shifted_mass sub]
  simp only [mass,increase,sum_sub_distrib,sum_mul]

theorem Failure.rises (h : Failure w n d) {A B : Finset ℕ} (a : A ⊆ range n)
    (b : B ⊆ range n) (lt : mass edge A < mass edge B) :
    mass (increase w d) A ≤ mass (increase w d) B := by
  have steps := stable_order (by rw [card_range];exact h.three) h.non h.pos h.gap h.fail
    (by rw [card_range];exact h.cap)
  have ne : A ≠ B := fun eq => lt.ne (congrArg (mass edge) eq)
  rcases h.gap _ a _ b ne with ab|ab
  · rw [← h.shifted_drift a,← h.shifted_drift b]
    exact (steps _ a _ b (by linarith [h.pos])).2
  have bad := (steps _ b _ a (by linarith [h.pos])).1
  rw [h.shifted_mass b,h.shifted_mass a] at bad
  linarith [mul_lt_mul_of_pos_right lt h.pos,h.pos]

/-- r(0) ≥ 0, r(1) ≥ r(0), and the next increment lies between
the earlier total excluding position zero and the whole earlier total. -/
def Rules (r : ℕ → ℝ) (n : ℕ) : Prop :=
  0 ≤ r 0 ∧ r 0 ≤ r 1 ∧ ∀ i, 2 ≤ i → i < n →
    mass r (range i) - r 0 ≤ r i ∧ r i ≤ mass r (range i)

theorem Failure.rules (h : Failure w n d) : Rules (increase w d) n := by
  have three := h.three
  have O : 0 ∈ range n := mem_range.mpr (by omega)
  have I : 1 ∈ range n := mem_range.mpr (by omega)
  have inc := h.rises (singleton_subset_iff.mpr O) (singleton_subset_iff.mpr I)
    (by norm_num [mass,edge])
  have non := h.rises (empty_subset _) (singleton_subset_iff.mpr O) (by norm_num [mass,edge])
  simp only [mass,sum_empty,sum_singleton] at inc non
  refine ⟨non,inc,fun i lo hi => ?_⟩
  have o : 0 ∈ range i := mem_range.mpr (by omega)
  have first : mass edge ((range i).erase 0) + edge 0 = mass edge (range i) :=
    sum_erase_add _ _ o
  have total := (edge_works i lo).1
  have one : mass edge {i} = 2^i := by simp [mass,beyond lo]
  have sub : range i ⊆ range n := range_mono hi.le
  have pos : ({i} : Finset ℕ) ⊆ range n := singleton_subset_iff.mpr (mem_range.mpr hi)
  have a := h.rises ((erase_subset 0 _).trans sub) pos
    (by linarith [show edge 0 = 2 by norm_num [edge]])
  have b := h.rises pos sub (by linarith)
  have e : mass (increase w d) ((range i).erase 0) + increase w d 0 =
      mass (increase w d) (range i) := sum_erase_add _ _ o
  have s : mass (increase w d) {i} = increase w d i := by simp [mass]
  constructor <;> linarith

#print axioms Failure.rises
#print axioms Failure.rules
end BinarySlices
