import RouteBounds

/-! A faithful handoff can still go dark. The availability question has
one quantifier over all allowed losses and another over surviving reports. -/
namespace PrimeWorkshop.Readable
open PrimeWorkshop.Routes PrimeWorkshop.RouteBounds
open CleanPeaches.Residue

variable {ι σ : Type*} [DecidableEq σ]
variable {v : ι → ℕ} {s t : Finset ι} {k : ℕ}
variable (plans : Plans ι σ)

def available (s : Finset ι) (k : ℕ) :=
  ∀ gone : Finset σ, gone.card ≤ k → (live plans s gone).Nonempty

theorem direct (s : Finset ι) (k : ℕ) :
    available plans s k ↔ ∀ gone : Finset σ, gone.card ≤ k → ¬hit (ways plans s) gone := by
  simp only [available,← stops_iff]
  simp [live,stops,Finset.Nonempty]

theorem no_limit (s : Finset ι) :
    (∀ k, available plans s k) ↔ ∅ ∈ ways plans s := by
  constructor
  · intro safe
    by_contra miss
    have absent (q) (hq : q ∈ ways plans s) (sub : q ⊆ ∅) : False :=
      miss (Finset.Subset.antisymm sub (Finset.empty_subset _) ▸ hq)
    obtain ⟨gone,_,cuts,_⟩ := expose _ ∅ absent
    exact (direct plans s _).mp (safe gone.card) gone le_rfl cuts
  intro mem k
  exact (direct ..).mpr fun gone _ all => all _ mem (by simp)

theorem empty_test (s : Finset ι) (v : ι → ℕ) :
    agree (Loss.observe v s) 1 1 ↔ ¬s.Nonempty := by
  rw [Loss.reading]
  simp [Finset.Nonempty,Nat.mod_one]

/-- Preservation transfers the original availability result in either
direction. It does not supply a positive guarantee by itself. -/
theorem transfers (ok : keeps plans v s t k) :
    available plans s k ↔ available plans t k := by
  refine forall_congr' fun gone => forall_congr' fun le => ?_
  have e := ok gone le
  have same : agree (Loss.observe v (live plans t gone)) 1 1 ↔
      agree (Loss.observe v (live plans s gone)) 1 1 := by rw [e]
  rw [empty_test,empty_test] at same
  exact not_iff_not.mp same.symm

/-- Every route goes through the same required supplier. Even keeping
every report cannot prevent losing all of them simultaneously. -/
theorem shared_loss (s : Finset ι) (v : ι → ℕ) (a : σ) (one : 1 ≤ k)
    (common : shared plans s a) : keeps plans v s s k ∧ ¬available plans s k := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro safe
  exact (direct ..).mp safe {a} (by simpa) ((stops_iff ..).mp ((single ..).mpr common))

end PrimeWorkshop.Readable
