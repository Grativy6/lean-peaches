import Three
namespace MirrorResidue
/-- On 1 through 23, use residues modulo 8. The three used colors
each repeat with step 8. The other three colors are all eligible. -/
def demo (x : Nat) : Nat :=
  if x%2 = 1 then 0 else if x%4 = 2 then 1 else 2

theorem demo_specs :
    Reflects 8 demo ∧ PartialOK 8 demo ∧
    (∀ i, Eligible 8 demo i ↔ 3 ≤ i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold Ordinary at hx
    unfold demo
    repeat' first | omega | split at *
  · intro x y hx hy hz he h
    unfold Ordinary at *
    unfold demo at he h
    repeat' first | omega | split at *
  · intro i
    constructor
    · intro h
      have h₀ := h 1 9 (by unfold Ordinary; omega) (by unfold Ordinary; omega) (by omega)
      have h₁ := h 2 10 (by unfold Ordinary; omega) (by unfold Ordinary; omega) (by omega)
      have h₂ := h 4 12 (by unfold Ordinary; omega) (by unfold Ordinary; omega) (by omega)
      simp [demo] at h₀ h₁ h₂
      omega
    · intro h x y _ _ _ e
      unfold demo at e
      repeat' first | omega | split at *


theorem example23 :
    ¬ PairDecoder 8 demo (fun i => i < 6) (Bool × Bool) ∧
    PairDecoder 8 demo (fun i => i < 6) (Bool × Bool × Bool) := by
  obtain ⟨refl,ps,elig⟩ := demo_specs
  constructor
  · exact three_eligible_obstruct_two_bits (a:=3) (b:=4) (d:=5)
      (by decide) refl ps (by decide) (by decide) (by decide)
      ((elig 3).mpr (by decide)) ((elig 4).mpr (by decide)) ((elig 5).mpr (by decide))
      (by decide) (by decide) (by decide)
  · obtain ⟨r,q⟩ := three_bits_for_three 8 demo 3 4 5
    refine ⟨r,?_⟩
    intro i j ai aj h
    obtain ⟨hne,ei,ej⟩ := (completion_iff (by decide) refl ps).mp h
    have u := (elig i).mp ei
    have v := (elig j).mp ej
    exact q i j (by unfold Among; omega) (by unfold Among; omega) hne
end MirrorResidue
