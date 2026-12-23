import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic
import Mathlib.Algebra.QuadraticAlgebra.Basic

noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Fourteen
abbrev D := ℤ_[2]
abbrev I := Fin 14
abbrev H := Fin 12
abbrev J := Fin 20
abbrev L := Fin 11
abbrev K := Fin 19
abbrev V := J → ℕ
abbrev RawPoly := Polynomial ℤ
def p : RawPoly := X^14-77*X^13+2821*X^12-62881*X^11+947947*X^10-10081071*X^9+77889383*X^8-435638203*X^7+1793239448*X^6-5043110072*X^5+11111159696*X^4-8346754416*X^3+30605906304*X^2+57424792320*X+87178291200
def f {R : Type} [CommRing R] (x : R) : R := x^14-77*x^13+2821*x^12-62881*x^11+947947*x^10-10081071*x^9+77889383*x^8-435638203*x^7+1793239448*x^6-5043110072*x^5+11111159696*x^4-8346754416*x^3+30605906304*x^2+57424792320*x+87178291200

theorem p_monic : p.Monic := by unfold p; monicity!
theorem p_deg : p.natDegree = 14 := by unfold p; compute_degree!

theorem p_at {R : Type} [CommRing R] (x : R) : aeval x p = f x := by
  unfold p f
  simp [map_ofNat]

def Split {R : Type} [CommRing R] (r : I → R) : Prop :=
  p.map (algebraMap ℤ R) = ∏ i, (X - C (r i))

def Nraw (g : RawPoly) := resultant p g 14 g.natDegree

theorem prod_raw {R : Type} [CommRing R] [Nontrivial R] (r : I → R)
    (hr : Split r) (g : RawPoly) :
    (Nraw g : R) = ∏ i, aeval (r i) g := by
  have e : (∏ i, (X - C (r i))).natDegree = 14 := by
    rw [← hr, p_monic.natDegree_map, p_deg]
  have u := resultant_prod_left univ (fun i => X - C (r i))
    (g.map (algebraMap ℤ R)) g.natDegree (by simp) natDegree_map_le
  rw [e] at u
  unfold Nraw
  rw [show ((resultant p g 14 g.natDegree : ℤ) : R) = algebraMap ℤ R
     (resultant p g 14 g.natDegree) by simp, ← resultant_map_map, hr, u]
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

end Fourteen
