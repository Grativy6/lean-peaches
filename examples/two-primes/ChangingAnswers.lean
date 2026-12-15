import Preserved
import Lean.Util.CollectAxioms

/-! Examples of queries that are different even with identical evidence. -/
namespace PrimeWorkshop.Change
open TwoVisits CleanPeaches.FirstDifferent

theorem new_now (b v : ℕ) :
    resolves change Prod.snd (paths (plusMinusMinus,green,seven)) b v ↔
    21 ≤ b ∧ b < 43 ∧ v = 50 := by
  simpa [change] using (window change Prod.snd long.1 (by decide) (by decide) b).2 v

theorem new_then (b v : ℕ) :
    resolves change Prod.fst (paths (plusMinusMinus,green,seven)) b v ↔
    21 ≤ b ∧ b < 48 ∧ v = 29 := by
  simpa [change] using (window change Prod.fst long.2 (by decide) (by decide) b).2 v

/-- The two prices on the competing endings at 29 cannot be separated. -/
theorem pair29 : paths (both 29) = [(2,8),(2,29),(29,8),(29,29)] := by decide +kernel

theorem double29 (b h : ℕ) :
    resolves change Prod.snd (legal (both 29) h) b 29 ↔
    (b < 6 ∨ h < 3) ∧ (b < 21 ∨ h < 2) := by
  rw [resolves_iff]
  have always : (29,29) ∈ legal (both 29) h :=
    legal_iff.mpr ⟨by simp [pair29],by simp [changed,mark]⟩
  have fit : ∃ p ∈ legal (both 29) h, change p ≤ b := ⟨(29,29),always,by simp [change]⟩
  rw [and_iff_right fit,Prod.forall]
  simp only [legal_iff,pair29,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq,and_imp]
  have firstCost : changed 2 8 = 3 := by decide
  have secondCost : changed 29 8 = 2 := by decide
  constructor
  · intro all
    have f := all 2 8 (by simp)
    have g := all 29 8 (by simp)
    simp [firstCost,change] at f
    simp [secondCost,change] at g
    omega
  · intro hcost a z e hp bnd
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [firstCost] at hp
      simp [change] at bnd
      omega
    · rfl
    · rw [secondCost] at hp
      simp [change] at bnd
      omega
    · rfl

/-- A compressed list sufficient for the current value need not retain
a competitor for the earlier value. -/
theorem changed_question :
    resolves change Prod.fst (last (both 30)) 9 30 ∧
    ¬ resolves change Prod.fst (paths (both 30)) 9 30 := by
  rw [at30.1,then30,resolves_iff]
  simp [change]

open Lean in
run_cmd do
  let results := [``resolves_iff,``equivalent_iff,``CleanPeaches.FirstDifferent.append,``short,``retained,``preserves,
    ``CleanPeaches.FirstDifferent.merge,``window,``needs_two,``tiers_length,``tiers_preserve,
    ``fits,``close,``at30,``atTwentyNine,``long,``allSix,``complete,``limits,``full,``now30,``then30,
    ``then43,``finalCurrent,``finalPast,``gapCheck,``between,``spans,``from_first_to_last,
    ``keep_disagreement,``absolute,``divides_move,``by_distance,``legal_iff,``one_sheet,
    ``thirtyNine,``free,``two_budgets,``new_now,``new_then,``pair29,``double29,``changed_question]
  for c in results do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"
  logInfo m!"{results.length} named movement results checked."

end PrimeWorkshop.Change
