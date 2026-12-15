import Originals
import Mathlib.Tactic

/-! Withdrawal touches a row identity, even when the value is repeated.
We compare both lists after the same withdrawals. -/
namespace PrimeWorkshop.Loss
open CleanPeaches.Residue
variable {ι : Type*} [DecidableEq ι]

noncomputable def observe (v : ι → ℕ) (s : Finset ι) := summarize (s.toList.map v)

def keeps (v : ι → ℕ) (all chosen : Finset ι) (k : ℕ) :=
  ∀ gone : Finset ι, gone.card ≤ k → observe v (chosen \ gone) = observe v (all \ gone)

/-- The rows that prevent unanimity at this specific remainder. -/
def against (v : ι → ℕ) (s : Finset ι) (m r : ℕ) :=
  s.filter fun i => v i % m ≠ r

variable {v : ι → ℕ} {s t : Finset ι} {k : ℕ}

omit [DecidableEq ι] in
theorem reading (v : ι → ℕ) (s : Finset ι) (m r : ℕ) :
    agree (observe v s) m r ↔ ∀ i ∈ s, v i % m = r := by
  simp [observe,agrees_iff]

omit [DecidableEq ι] in
theorem equality (v : ι → ℕ) (s t : Finset ι) :
    observe v s = observe v t ↔
    ∀ m, 0 < m → ∀ r, (agree (observe v s) m r ↔ agree (observe v t) m r) := by
  constructor
  · intro eq
    simp [eq]
  intro h
  have empties (u : Record) : u = none ↔ agree u 1 1 := by
    cases u <;> simp [agree,Nat.mod_one]
  have eq : observe v s = none ↔ observe v t = none := by
    rw [empties,empties]
    exact h 1 (by decide) 1
  apply (all_moduli ..).mp
  exact ⟨eq,fun m hm r => and_congr (not_congr eq) (h m hm r)⟩

theorem erase (v : ι → ℕ) (s gone : Finset ι) (m r : ℕ) :
    agree (observe v (s \ gone)) m r ↔ against v s m r ⊆ gone := by
  simp only [reading,Finset.subset_iff,against,Finset.mem_filter,Finset.mem_sdiff]
  grind

omit [DecidableEq ι] in
theorem fewer (v : ι → ℕ) (sub : t ⊆ s) (m r : ℕ) :
    against v t m r ⊆ against v s m r :=
  Finset.filter_subset_filter _ sub

/-- Keep every dissenter, or keep enough that at least one must survive.
The test m = 1, r = 1 also protects the distinction between empty and present. -/
theorem threshold (sub : t ⊆ s) :
    keeps v s t k ↔ ∀ m, 0 < m → ∀ r,
      against v t m r = against v s m r ∨ k < (against v t m r).card := by
  constructor
  · intro h m pos r
    by_cases le : (against v t m r).card ≤ k
    · have eq := (equality ..).mp (h _ le) m pos r
      rw [erase,erase] at eq
      exact Or.inl (Finset.Subset.antisymm (fewer v sub m r) (eq.mp (by exact fun _ a => a)))
    exact Or.inr (lt_of_not_ge le)
  · intro h gone size
    apply (equality ..).mpr
    intro m pos r
    rw [erase,erase]
    refine ⟨fun enough => ?_,fun all => (fewer v sub m r).trans all⟩
    rcases h m pos r with eq|lt
    · rwa [←eq]
    exact (lt.not_ge ((Finset.card_le_card enough).trans size)).elim

theorem count (sub : t ⊆ s) :
    keeps v s t k ↔ ∀ m, 0 < m → ∀ r,
      min (k+1) (against v s m r).card ≤ (against v t m r).card := by
  rw [threshold sub]
  refine forall_congr' fun m => forall_congr' fun _ => forall_congr' fun r => ?_
  have e : against v t m r = against v s m r ↔
      (against v s m r).card ≤ (against v t m r).card :=
    ⟨fun eq => by rw [eq], Finset.eq_of_subset_of_card_le (fewer v sub m r)⟩
  rw [e]
  omega

/-- A failing test supplies an explicit set of withdrawals, without any search
through subsets of the input. -/
theorem exhibit (sub : t ⊆ s) {m r : ℕ} (pos : 0 < m)
    (fail : (against v t m r).card < min (k+1) (against v s m r).card) :
    let gone := against v t m r
    gone.card ≤ k ∧ observe v (t \ gone) ≠ observe v (s \ gone) := by
  dsimp only
  refine ⟨by omega, fun eq => ?_⟩
  have atR := (equality ..).mp eq m pos r
  rw [erase,erase] at atR
  have same := Finset.Subset.antisymm (fewer v sub m r) (atR.mp (fun _ a => a))
  rw [same] at fail
  omega

end PrimeWorkshop.Loss
