import Binary

/-! Full equality statement for the Porch model, including shared cells.
At equality Room A's theorem removes the overlaps. Apply the sum theorem
to the surviving singletons. -/
namespace BinarySlices
open Finset SharedSlices

variable {V : Type} [Fintype V] [DecidableEq V]
  {w : Finset V → ℝ} {d : ℝ}

noncomputable def single (w : Finset V → ℝ) (i : V) := w {i}

theorem additive (zero : ∀ T : Finset V, 2 ≤ T.card → w T = 0)
    (S : Finset V) : reading w S = mass (single w) S := by
  let f : Finset V → ℝ := fun t => if Disjoint S t then (0:ℝ) else w t
  let image := S.image fun i => ({i} : Finset V)
  have reduced : reading w S = ∑ t ∈ image, f t := by
    apply Eq.symm
    apply sum_subset (subset_univ image) (f:=f)
    intro T _ outside
    by_cases full : 2 ≤ T.card
    · simp [f,zero T full]
    by_cases nil : T = ∅
    · simp [nil,f]
    have one : T.card = 1 := by
      have := card_pos.mpr (ne_empty_iff_nonempty.mp nil)
      omega
    obtain ⟨i,rfl⟩ := card_eq_one.mp one
    have out : i ∉ S := fun h => outside (mem_image_of_mem _ h)
    simp [f,out]
  rw [reduced]
  unfold image
  rw [sum_image]
  · exact sum_congr rfl fun i h => by simp [f,h,single]
  intro i _ j _ e
  simpa using e

theorem all_mass (w : Finset V → ℝ) : reading w univ = usedMass w := by
  have all (T : Finset V) : Disjoint univ T ↔ T = ∅ := by
    rw [Finset.disjoint_left]
    constructor
    · intro h
      ext i
      simp [h (mem_univ i)]
    rintro rfl
    simp
  simp [reading,usedMass,all]

theorem empty_separated (two : 2 ≤ Fintype.card V) (non : ∀ t, 0 ≤ w t)
    (pos : 0 < d) (spaced : separates w d)
    (zero : ∀ T : Finset V, 2 ≤ T.card → w T = 0) :
    apart (single w) univ d := by
  have lower (A : Finset V) (h : A ≠ ∅) : d ≤ mass (single w) A := by
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp h
    have above : (univ.erase i : Finset V) ≠ ∅ := by
      have eq := card_erase_add_one (mem_univ i)
      rw [card_univ] at eq
      exact ne_empty_iff_nonempty.mpr (card_pos.mp (by omega))
    have less := erase_ssubset (mem_univ i)
    have sep := spaced _ above univ (ne_empty_of_mem (mem_univ i)) (ne_of_ssubset less)
    rw [additive zero,additive zero] at sep
    have eq : single w i + mass (single w) (univ.erase i) = mass (single w) univ :=
      add_sum_erase _ _ (mem_univ i)
    have good (x : V) : 0 ≤ single w x := non _
    have step : d ≤ single w i := by rcases sep with a|a <;> linarith [good i]
    exact step.trans (single_le_sum (f:=single w) (fun x _ => good x) hi)
  intro A _ B _ ne
  by_cases nilA : A = ∅
  · subst A
    exact .inl (by simpa [mass] using lower B (Ne.symm ne))
  by_cases nilB : B = ∅
  · subst B
    exact .inr (by simpa [mass] using lower A ne)
  simpa only [additive zero] using spaced A nilA B nilB ne

theorem only_binary (two : 2 ≤ Fintype.card V) (non : ∀ t, 0 ≤ w t)
    (pos : 0 < d) (spaced : separates w d) (unit : usedMass w ≤ 1)
    (opt : ((2:ℝ)^Fintype.card V - 1)*d = 1) :
    usedMass w = 1 ∧ (∀ T : Finset V, 2 ≤ T.card → w T = 0) ∧
    ∀ i : V, w {i} = 2^(smaller (single w) univ i).card*d := by
  obtain ⟨all,zero⟩ := (rigidity two non spaced unit).2 opt
  have eq : mass (single w) univ = ((2:ℝ)^(univ : Finset V).card-1)*d := by
    rw [←additive zero,all_mass,all,card_univ,opt]
  exact ⟨all,zero,fun i => binary _ (fun x _ => non _) pos
    (empty_separated two non pos spaced zero) eq i (mem_univ i)⟩

#print axioms only_binary
end BinarySlices
