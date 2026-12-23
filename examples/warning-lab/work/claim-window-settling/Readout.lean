import Equivalence
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Polynomial

/- A coherent stream of low digits is one 2-adic integer. The critical
   test can be expressed using actual points, without a choice of lifts. -/
noncomputable section
namespace Window.Settling
open Polynomial

abbrev D := ℤ_[2]
abbrev view (b : ℕ) : D →+* ZMod (2^b) := PadicInt.toZModPow b

def Reports (z : D) (y : ℕ → ℕ) : Prop := ∀ b, view b z = (y b : ZMod (2^b))

theorem coarsen {a b : ℕ} (le : a ≤ b) {x z : D} (e : view b x = view b z) :
    view a x = view a z := by
  have h := congrArg (ZMod.castHom (pow_dvd_pow 2 le) (ZMod (2^a))) e
  exact (show (ZMod.castHom (pow_dvd_pow 2 le) (ZMod (2^a))).comp (view b) = view a
    from PadicInt.zmod_cast_comp_toZModPow _ _ le) ▸
    (show ((ZMod.castHom (pow_dvd_pow 2 le) (ZMod (2^a))).comp (view b)) x =
      ((ZMod.castHom (pow_dvd_pow 2 le) (ZMod (2^a))).comp (view b)) z from h)

theorem Reports.compatible {z : D} {y : ℕ → ℕ} (r : Reports z y) : Stream y := by
  intro a b le
  have e : view b z = view b (y b) := by rw [map_natCast,r]
  have d := coarsen le e
  rwa [map_natCast,r,ZMod.natCast_eq_natCast_iff] at d

theorem visible {X : Type} [TopologicalSpace X] {f : X → D} (hf : Continuous f)
    (w : D) (q : ℕ) : IsClosed {x | view q (f x) = view q w} := by
  have eq : {x | view q (f x) = view q w} =
      {x | ‖f x-w‖ ≤ ((2:ℕ):ℝ)^(-(q:ℤ))} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
      RingHom.mem_ker,map_sub,sub_eq_zero]
  rw [eq]
  exact isClosed_le (hf.sub continuous_const).norm continuous_const

theorem realize {y : ℕ → ℕ} (s : Stream y) : ∃! z : D, Reports z y := by
  let T (n : ℕ) := {x : D | view n x = view n (y n)}
  have step (i : ℕ) : T (i+1) ⊆ T i := by
    intro x hx
    have e := coarsen (Nat.le_succ i) (show view (i+1) x = view (i+1) (y (i+1)) from hx)
    refine e.trans ?_
    rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
    exact (s _ _ (Nat.le_succ i)).symm
  have closed (n : ℕ) : IsClosed (T n) := visible (f:=id) continuous_id (y n) n
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T step
    (fun i => ⟨(y i:D),rfl⟩) (closed 0).isCompact closed
  have rep : Reports z y := fun i =>
    (show view i z = view i (y i) from Set.mem_iInter.mp hz i).trans (map_natCast _ _)
  exact ⟨z,rep,fun w hw => PadicInt.ext_of_toZModPow.mp fun i => (hw i).trans (rep i).symm⟩

def binaryPolynomial (k : ℕ) : D[X] := (cleared k).map (Int.castRingHom D)

theorem eval_nat (k n : ℕ) : (binaryPolynomial k).eval (n:D) = (((cleared k).eval (n:ℤ) : ℤ) : D) := by
  simp [binaryPolynomial]

theorem eval_slope (k n : ℕ) :
    (binaryPolynomial k).derivative.eval (n:D) = (((cleared k).derivative.eval (n:ℤ) : ℤ) : D) := by
  rw [binaryPolynomial,derivative_map]
  simp

end Window.Settling
