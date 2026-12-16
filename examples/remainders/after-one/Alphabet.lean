import Shifts

/-! Build one finite alphabet and one encoding function for all rosters
with the same given pre-withdrawal record and named post-withdrawal periods. -/
noncomputable section
namespace PrimeWorkshop.Common
open Finset CleanPeaches.Residue
variable {I : Type*} [DecidableEq I] (v : I → ℕ) (s : Finset I)

theorem known_decode (size : 3 ≤ s.card) (hp : 0 < joint v s)
    (w : I → ℕ) (hw : known v s w) :
    ∃ k : Fin (joint v s / period v s), ∀ i∈s,
      record w (s.erase i) = some (make (after v s i)
        (((record v s).map Class.base).getD 0 + period v s * k.val)) := by
  have eq : joint v s = joint w s := Finset.lcm_congr rfl hw.2
  have sameP : period v s = period w s := by rw [period,period,hw.1]
  obtain ⟨b,k,old,lt,bound,h⟩ := upper w s size (by rwa [← eq])
  refine ⟨⟨k,by rwa [eq,sameP]⟩,?_⟩
  intro i hi
  change record w (s.erase i) = some (make (after v s i)
    (((record v s).map Class.base).getD 0 + period v s * k))
  rw [hw.1,sameP,hw.2 i hi,old]
  simpa only [make,Option.map_some,Option.getD_some,Nat.mod_eq_of_lt lt] using h i hi

theorem code_exists (size : 3 ≤ s.card) (hp : 0 < joint v s) :
    ∃ code : (I → ℕ) → Fin (joint v s / period v s), encodes v s code := by
  classical
  have zero : known v s v := ⟨rfl,fun _ _ ↦ rfl⟩
  let spare := (known_decode v s size hp v zero).choose
  let pick := fun w ↦ if h : known v s w then (known_decode v s size hp w h).choose else spare
  refine ⟨pick,?_⟩
  intro a b ha hb e i hi
  have same : (known_decode v s size hp a ha).choose =
      (known_decode v s size hp b hb).choose := by
    simpa only [pick,dite_eq_left ha,dite_eq_left hb] using e
  rw [(known_decode v s size hp a ha).choose_spec i hi,
      (known_decode v s size hp b hb).choose_spec i hi,same]

/-- A size k alphabet is enough exactly when it reaches the ratio. -/
theorem price_iff (size : 3 ≤ s.card) (hp : 0 < joint v s) (k : ℕ) :
    (∃ code : (I → ℕ) → Fin k, encodes v s code) ↔ joint v s / period v s ≤ k := by
  constructor
  · rintro ⟨code,ok⟩
    simpa using exact_lower v s size hp code ok
  · intro bound
    obtain ⟨code,ok⟩ := code_exists v s size hp
    refine ⟨fun w ↦ Fin.castLE bound (code w),?_⟩
    intro a b ha hb eq
    exact ok a b ha hb (Fin.ext (congrArg (fun z : Fin k ↦ z.val) eq))

#print axioms known_decode
#print axioms code_exists
#print axioms price_iff
end PrimeWorkshop.Common
