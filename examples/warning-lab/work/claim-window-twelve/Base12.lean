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
namespace Twelve
abbrev D := ℤ_[2]
abbrev I := Fin 12
abbrev J := Fin 18
abbrev L := Fin 11
abbrev K := Fin 17
abbrev V := J → ℕ
abbrev RawPoly := Polynomial ℤ
def p : RawPoly := X^12-54*X^11+1397*X^10-21450*X^9+218823*X^8-1508562*X^7+7374191*X^6-23551110*X^5+58206676*X^4-48306984*X^3+173699712*X^2+312888960*X+479001600
def f {R : Type} [CommRing R] (x : R) : R := x^12-54*x^11+1397*x^10-21450*x^9+218823*x^8-1508562*x^7+7374191*x^6-23551110*x^5+58206676*x^4-48306984*x^3+173699712*x^2+312888960*x+479001600

theorem p_monic : p.Monic := by unfold p; monicity!
theorem p_deg : p.natDegree = 12 := by unfold p; compute_degree!

theorem p_at {R : Type} [CommRing R] (x : R) : aeval x p = f x := by
  unfold p f
  simp [map_ofNat]

def Split {R : Type} [CommRing R] (r : I → R) : Prop :=
  p.map (algebraMap ℤ R) = ∏ i, (X - C (r i))

def Nraw (g : RawPoly) := resultant p g 12 g.natDegree

theorem prod_raw {R : Type} [CommRing R] [IsDomain R] (r : I → R)
    (hr : Split r) (g : RawPoly) :
    (Nraw g : R) = ∏ i, aeval (r i) g := by
  have e : (∏ i, (X - C (r i))).natDegree = 12 := by
    rw [← hr, p_monic.natDegree_map, p_deg]
  have u := resultant_prod_left univ (fun i => X - C (r i))
    (g.map (algebraMap ℤ R)) g.natDegree (by simp) natDegree_map_le
  rw [e] at u
  unfold Nraw
  rw [show ((resultant p g 12 g.natDegree : ℤ) : R) = algebraMap ℤ R
     (resultant p g 12 g.natDegree) by simp, ← resultant_map_map, hr, u]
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

end Twelve
