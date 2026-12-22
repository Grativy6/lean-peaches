import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Four
abbrev D := ℤ_[2]
abbrev I := Fin 4
abbrev J := Fin 6
abbrev L := Fin 3
abbrev V := J → ℕ
abbrev Poly := Polynomial ℤ
def p : Poly := X^4 - 2*X^3 + 11*X^2 + 14*X + 24
def f {R : Type} [CommRing R] (x : R) : R := x^4 - 2*x^3 + 11*x^2 + 14*x + 24

theorem p_monic : p.Monic := by unfold p; monicity!
theorem p_deg : p.natDegree = 4 := by unfold p; compute_degree!

theorem p_at {R : Type} [CommRing R] (x : R) : aeval x p = f x := by
  unfold p f
  simp [map_ofNat]

def Split {R : Type} [CommRing R] (r : I → R) : Prop :=
  p.map (algebraMap ℤ R) = ∏ i, (X - C (r i))

def N (g : Poly) := resultant p g 4 g.natDegree

theorem prod_at {R : Type} [CommRing R] [IsDomain R] (r : I → R)
    (hr : Split r) (g : Poly) :
    (N g : R) = ∏ i, aeval (r i) g := by
  have e : (∏ i, (X - C (r i))).natDegree = 4 := by
    rw [← hr, p_monic.natDegree_map, p_deg]
  have u := resultant_prod_left univ (fun i => X - C (r i))
    (g.map (algebraMap ℤ R)) g.natDegree (by simp) natDegree_map_le
  rw [e] at u
  unfold N
  rw [show ((resultant p g 4 g.natDegree : ℤ) : R) = algebraMap ℤ R
     (resultant p g 4 g.natDegree) by simp, ← resultant_map_map, hr, u]
  apply prod_congr rfl
  intro i _
  have w := resultant_X_sub_C_pow_left (r i)
    (g.map (algebraMap ℤ R)) 1 g.natDegree natDegree_map_le
  rw [pow_one] at w
  simpa [eval_map, aeval_def] using w

theorem product_eq {R : Type} [CommRing R] (r : I → R) (hr : Split r)
    (x : R) : f x = ∏ i, (x - r i) := by
  rw [← p_at, aeval_def, ← eval_map, hr,eval_prod]
  simp

theorem root_at {R : Type} [CommRing R] (r : I → R) (hr : Split r)
    (i : I) : f (r i) = 0 := by
  rw [product_eq r hr]
  exact prod_eq_zero (mem_univ i) (sub_self _)

def word (g : J → Poly) (a : V) : Poly := ∏ j, g j ^ a j

theorem word_at {R : Type} [CommRing R] (x : R) (g : J → Poly) (a : V) :
    aeval x (word g a) = ∏ j, (aeval x (g j)) ^ a j := by
  simp [word]

end Four
