import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith

noncomputable section
namespace Stripes.Phase
open unitInterval

abbrev Box := I × I

/-- Lift the contraction of the square to its corner through exp. -/
theorem continuous_sqrt (f : Box → ℂ) (hf : Continuous f) (nz : ∀ x, f x ≠ 0) :
    ∃ g : Box → ℂ, Continuous g ∧ ∀ x, g x * g x = f x := by
  let H : C(I × Box, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨f (t.1*t.2.1,t.1*t.2.2),nz _⟩,by fun_prop⟩
  let c : C(Box, ℂ) := ⟨fun _ => Complex.log (f (0,0)),continuous_const⟩
  have start (x : Box) : H (0,x) = (⟨(c x).exp,Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    change f ((0:I)*x.1,(0:I)*x.2) = Complex.exp (Complex.log (f (0,0)))
    rw [zero_mul,zero_mul,Complex.exp_log (nz _)]
  let lift := Complex.isCoveringMap_exp.liftHomotopy H c start
  refine ⟨fun x => Complex.exp (lift (1,x)/2),by fun_prop,?_⟩
  intro x
  have e := congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H c start) (1,x))
  change Complex.exp (lift (1,x)) = f ((1:I)*x.1,(1:I)*x.2) at e
  rw [one_mul,one_mul] at e
  rw [← Complex.exp_add,add_halves]
  exact e

theorem signs {f : I → ℝ} (h : Continuous f) (nz : ∀ x, f x ≠ 0) :
    0 < f 0 ↔ 0 < f 1 := by
  constructor
  · intro pos
    by_contra! bad
    obtain ⟨x,z⟩ := intermediate_value_univ 1 0 h (show (0:ℝ) ∈ Set.Icc _ _ from ⟨bad,pos.le⟩)
    exact nz x z
  · intro pos
    by_contra! bad
    obtain ⟨x,z⟩ := intermediate_value_univ 0 1 h (show (0:ℝ) ∈ Set.Icc _ _ from ⟨bad,pos.le⟩)
    exact nz x z

/-- A strict two-dimensional intermediate value theorem. -/
theorem crossing (f g : Box → ℝ) (cf : Continuous f) (cg : Continuous g)
    (bottom : ∀ x : I, f (x,0)<0) (top : ∀ x : I, 0<f (x,1))
    (left : ∀ y : I, 0<g (0,y)) (right : ∀ y : I, g (1,y)<0) :
    ∃ z : Box, f z=0 ∧ g z=0 := by
  by_contra bad
  let z (x : Box) : ℂ := f x + g x*Complex.I
  have re (x : Box) : (z x).re=f x := by simp [z]
  have im (x : Box) : (z x).im=g x := by simp [z]
  have nz (x : Box) : z x ≠ 0 := by
    intro eq
    apply bad
    exact ⟨x,by rw [← re,eq];rfl,by rw [← im,eq];rfl⟩
  obtain ⟨w,cw,eq⟩ := continuous_sqrt z (by unfold z;fun_prop) nz
  let a (x : Box) := (w x).re
  let b (x : Box) := (w x).im
  have ca : Continuous a := by unfold a;fun_prop
  have cb : Continuous b := by unfold b;fun_prop
  have real (x : Box) : a x*a x-b x*b x = f x := by rw [←re,←eq,Complex.mul_re]
  have imag (x : Box) : 2*(a x*b x) = g x := by
    rw [← im,←eq,Complex.mul_im]
    unfold a b
    ring
  have bot : 0 < b (0,0) ↔ 0 < b (1,0) := by
    apply signs (f:=fun x => b (x,0)) (by fun_prop)
    intro x h
    have r := real (x,0)
    rw [h] at r
    nlinarith [bottom x,sq_nonneg (a (x,0))]
  have hi : 0 < a (0,1) ↔ 0 < a (1,1) := by
    apply signs (f:=fun x => a (x,1)) (by fun_prop)
    intro x h
    have r := real (x,1)
    rw [h] at r
    nlinarith [top x,sq_nonneg (b (x,1))]
  have lhs : 0 < a (0,0) ↔ 0 < a (0,1) := by
    apply signs (f:=fun y => a (0,y)) (by fun_prop)
    intro y h
    have r := imag (0,y)
    rw [h] at r
    linarith [left y]
  have rhs : 0 < a (1,0) ↔ 0 < a (1,1) := by
    apply signs (f:=fun y => a (1,y)) (by fun_prop)
    intro y h
    have r := imag (1,y)
    rw [h] at r
    linarith [right y]
  have across := (lhs.trans hi).trans rhs.symm
  have plus : 0 < a (0,0)*b (0,0) := by linarith [imag (0,0),left 0]
  have minus : a (1,0)*b (1,0) < 0 := by linarith [imag (1,0),right 0]
  have nonzero : a (0,0) ≠ 0 := fun h => by rw [h,zero_mul] at plus;exact plus.false
  rcases lt_or_gt_of_ne nonzero with neg|pos
  · have p := neg_of_mul_pos_right plus neg.le
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (not_lt.mp (mt across.mpr neg.not_gt))
      (not_lt.mp (mt bot.mpr p.not_gt)))) minus
  · have p := pos_of_mul_pos_right plus pos.le
    exact (mul_pos (across.mp pos) (bot.mp p)).not_gt minus

end Stripes.Phase
