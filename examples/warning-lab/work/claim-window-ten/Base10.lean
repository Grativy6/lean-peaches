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
namespace Ten
abbrev D := ℤ_[2]
abbrev I := Fin 10
abbrev J := Fin 15
abbrev L := Fin 9
abbrev K := Fin 14
abbrev V := J → ℕ
abbrev RawPoly := Polynomial ℤ
def p : RawPoly := X^10-35*X^9+600*X^8-5790*X^7+36813*X^6-140595*X^5+408050*X^4-382060*X^3+1368936*X^2+2342880*X+3628800
def f {R : Type} [CommRing R] (x : R) : R := x^10-35*x^9+600*x^8-5790*x^7+36813*x^6-140595*x^5+408050*x^4-382060*x^3+1368936*x^2+2342880*x+3628800

theorem p_monic : p.Monic := by unfold p; monicity!
theorem p_deg : p.natDegree = 10 := by unfold p; compute_degree!

theorem p_at {R : Type} [CommRing R] (x : R) : aeval x p = f x := by
  unfold p f
  simp [map_ofNat]

def Split {R : Type} [CommRing R] (r : I → R) : Prop :=
  p.map (algebraMap ℤ R) = ∏ i, (X - C (r i))

def Nraw (g : RawPoly) := resultant p g 10 g.natDegree

theorem prod_raw {R : Type} [CommRing R] [IsDomain R] (r : I → R)
    (hr : Split r) (g : RawPoly) :
    (Nraw g : R) = ∏ i, aeval (r i) g := by
  have e : (∏ i, (X - C (r i))).natDegree = 10 := by
    rw [← hr, p_monic.natDegree_map, p_deg]
  have u := resultant_prod_left univ (fun i => X - C (r i))
    (g.map (algebraMap ℤ R)) g.natDegree (by simp) natDegree_map_le
  rw [e] at u
  unfold Nraw
  rw [show ((resultant p g 10 g.natDegree : ℤ) : R) = algebraMap ℤ R
     (resultant p g 10 g.natDegree) by simp, ← resultant_map_map, hr, u]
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

end Ten
