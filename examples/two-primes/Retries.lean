import OneCoin
import Lean.Util.CollectAxioms

/-! Repeating one hidden choice and making a fresh choice on each visit
give different disclosure probabilities. The source and the board stay fixed. -/
namespace PrimeWorkshop.ReturnPath
open Triangle

variable {n : ℕ}

theorem same_29 (t : Fin n → Bool) : Still possible 29 t ↔ t = fun _ => true := by
  constructor
  · rintro ⟨b,cb,ne,eq,h⟩
    funext i
    have oth : Other possible 29 (question (raw 29) (t i)) := ⟨b,cb,ne,eq,h i⟩
    have := mt (leak 29 (by decide) (t i)).mpr (not_not.mpr oth)
    simpa using this
  · rintro rfl
    exact ⟨50,by decide,by decide,by decide,fun _ => Or.inr rfl⟩

theorem same_48 (t : Fin n → Bool) : Still possible 48 t ↔ t = fun _ => false := by
  constructor
  · rintro ⟨b,cb,ne,eq,h⟩
    funext i
    have oth : Other possible 48 (question (raw 48) (t i)) := ⟨b,cb,ne,eq,h i⟩
    have := mt (leak 48 (by decide) (t i)).mpr (not_not.mpr oth)
    simpa using this
  · rintro rfl
    exact ⟨108,by decide,by decide,by decide,fun _ => Or.inr rfl⟩

open scoped Classical in
theorem fair (n : ℕ) :
    after possible (fun _ => 1/2) 29 n = (1/2)^n ∧
    after possible (fun _ => 1/2) 48 n = (1/2)^n := by
  simp [after, same_29, same_48]

/-- An alternative viable for a single observation can be held fixed
for any positive number of repetitions of that same observation. -/
theorem kept {Q : Type} (ask : Reading → Q → Prop) (d : ℕ) (q : Q) (hn : 0 < n) :
    Still ask d (fun _ : Fin n => q) ↔ Other ask d q := by
  constructor
  · rintro ⟨b,cb,ne,e,h⟩
    exact ⟨b,cb,ne,e,h ⟨0,hn⟩⟩
  · rintro ⟨b,cb,ne,e,h⟩
    exact ⟨b,cb,ne,e,fun _ => h⟩

/-- For the other thirteen callers there is a common alternative even
for the full history. 39 is distinguished by arrival alone. -/
theorem remaining (d : ℕ) (c : d ∈ calls) (h : d ≠ 29) (k : d ≠ 48) (z : d ≠ 39)
    (t : Fin n → Bool) : Still possible d (fun i => question (raw d) (t i)) := by
  have stable : ∀ a ∈ calls, a ≠ 29 → a ≠ 48 →
      question (raw a) true = question (raw a) false := by decide +kernel
  have hq (i : Fin n) : question (raw d) (t i) = question (raw d) false := by
    cases t i
    · rfl
    · exact stable d c h k
  have alt : Other possible d (question (raw d) false) := by
    by_contra bad
    simpa [h,k,z] using (leak d c false).mp bad
  obtain ⟨b,cb,ne,e,w⟩ := alt
  exact ⟨b,cb,ne,e,fun i => by simpa only [hq] using w⟩

open Lean in
run_cmd do
  let results := [``roster,``called,``arrival,``unavoidable,``half,``repeats_le,``repeated,
    ``coins,``good,``toss,``empty,``neighbors,``leak,``same_29,``same_48,``fair,``kept,``remaining]
  for c in results do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"
  logInfo m!"{results.length} named request results checked."

end PrimeWorkshop.ReturnPath
