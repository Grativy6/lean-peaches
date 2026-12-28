import Fare46

/- Below the uniform price, locate the entire gap at the first level. -/
namespace Overlap46
open Fare46

def works (v : ℕ) := ∃ t, feasible 3804 16982 v t

lemma criteria (v t : ℕ) :
    feasible 3804 16982 v t ↔
    2≤t ∧ 3133520*t+v+54 ≤ (3804*v+99)/100 ∧ v+54 ≤ 96445*t := by
  unfold feasible amount fee
  omega

theorem gap (v : ℕ) (low : 645993≤v) : works v ↔ v≤675061 ∨ 676788≤v := by
  constructor
  · rintro ⟨t,ok⟩
    have := (criteria v t).mp ok
    by_cases short : t≤7 <;> omega
  · rintro (small|high)
    · exact ⟨7,(criteria v 7).mpr (by omega)⟩
    · let t := (v+54+96444)/96445
      refine ⟨t,(criteria v t).mpr ?_⟩
      by_cases eight : t≤8 <;> unfold t at * <;> omega

end Overlap46
