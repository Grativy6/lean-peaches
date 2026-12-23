import PhaseCount
import Deadline
import CountBoth

noncomputable section
namespace Stripes.Phase
open Polynomial Window.Settling Window.Roots Window.Rung Window.Census

/-- Transfer the complex proof back to the rational polynomial. -/
theorem rational_separable (k : ℕ) :
    ((cleared k).map (Int.castRingHom ℚ)).Separable := by
  apply (separable_map (algebraMap ℚ ℂ)).mp
  rw [Polynomial.map_map,RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
    (Int.castRingHom ℂ)]
  exact separated k

theorem field_separable (k : ℕ) (A : Type*) [Field A] [CharZero A] :
    ((cleared k).map (Int.castRingHom A)).Separable := by
  have h := (rational_separable k).map (f:=algebraMap ℚ A)
  rwa [Polynomial.map_map,RingHom.ext_int ((algebraMap ℚ A).comp (Int.castRingHom ℚ))
    (Int.castRingHom A)] at h

/-- No repeated zero in a characteristic-zero integral domain. -/
theorem simple_in_domain (k : ℕ) {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (z : A)
    (root : aeval z (cleared k) = 0) : aeval z (cleared k).derivative ≠ 0 := by
  intro slope
  let f := algebraMap A (FractionRing A)
  let P := (cleared k).map (algebraMap ℤ A)
  have sep : (P.map f).Separable := by
    unfold P; rw [Polynomial.map_map,
      RingHom.ext_int (f.comp (algebraMap ℤ A)) (Int.castRingHom (FractionRing A))]
    exact field_separable k _
  have top : P.eval z=0 := by unfold P; rw [eval_map]; exact root
  have bottom : P.derivative.eval z=0 := by
    unfold P; rw [derivative_map,eval_map];exact slope
  have both := (show IsCoprime (P.map f) (P.map f).derivative from sep).map
    (evalRingHom (f z))
  change IsCoprime ((P.map f).eval (f z)) ((P.map f).derivative.eval (f z)) at both
  rw [derivative_map,eval_map_apply,eval_map_apply,top,bottom,map_zero] at both
  exact both.ne_zero_or_ne_zero.elim (fun h => h rfl) (fun h => h rfl)

theorem simple_binary (k : ℕ) : Simple (binaryPolynomial k) := by
  intro z root slope
  apply simple_in_domain k z
  · rw [aeval_def,←eval_map];exact root
  · rw [aeval_def,←eval_map,←derivative_map]
    exact slope

/-- The old zero-level resultant never vanishes. -/
theorem nonzero_test (k : ℕ) : testNumber k 0 ≠ 0 := by
  have sep := separated k
  have nonzero : resultant (overC k) (overC k).derivative k (k-1) ≠ 0 := by
    simpa only [natDegree_derivative,C_degree] using resultant_ne_zero _ _ sep
  rw [overC,derivative_map,resultant_map_map] at nonzero
  rw [testNumber,level,Nat.cast_zero,mul_zero,map_zero,sub_zero]
  exact fun bad => nonzero (by rw [bad,map_zero])

/-- An unconditional successful forest and an exact branch count for every
    positive allowance, at the original resultant-based deadline. -/
theorem always_count {k : ℕ} (hk : 0 < k) :
    ∃ c, forest k (Window.Settling.deadline k 0) 0 = some c ∧
      (seeds k (Window.Settling.deadline k 0)).length = (places k).card := by
  obtain ⟨c,ok⟩ := decision hk (nonzero_test k)
  exact ⟨c,ok,exact_count hk ok⟩

theorem always_settled {k : ℕ} (hk : 0 < k) : ∃ J c, Settled k J c :=
  settled_of_test hk (nonzero_test k)

end Stripes.Phase
