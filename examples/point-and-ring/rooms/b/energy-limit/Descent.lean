import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Conditional analytic steps for the three-reading problem.
These statements do not assume a minimizing finite tuple of widths. -/
noncomputable section
namespace RingLab.EnergyLimit
open Filter Set
open scoped Topology InnerProductSpace

/-- Repair a zero first variation of the pressure with an O(t²)
correction. A prescribed finite quadratic price stays below t. -/
theorem adjust (A B C L : ℝ) (a : 0<A) (cost : 0≤L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ u ∈ Icc (-2*A*t^2) 0,
      u + A*t^2 + 2*B*t*u + C*u^2 = 0 ∧ L*(t^2+|u|)<t := by
  let p := fun t : ℝ => -A - 4*A*B*t + 4*C*A^2*t^2
  have pc : ContinuousAt p 0 := by unfold p; fun_prop
  have neg : ∀ᶠ t in 𝓝[>] (0:ℝ), p t < 0 :=
    pc.continuousWithinAt.eventually (gt_mem_nhds (show p 0 < 0 by simp [p,a]))
  let q := fun t : ℝ => L*(1+2*A)*t
  have qc : ContinuousAt q 0 := by unfold q; fun_prop
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), q t < 1 :=
    qc.continuousWithinAt.eventually (gt_mem_nhds (show q 0 < 1 by simp [q]))
  filter_upwards [neg,small,self_mem_nhdsWithin] with t lo hi ht
  have pos : 0<t := ht
  let g := fun u : ℝ => u+A*t^2+2*B*t*u+C*u^2
  have closed : -2*A*t^2 ≤ 0 := by nlinarith [mul_pos a (sq_pos_of_pos pos)]
  have first : g (-2*A*t^2) ≤ 0 := by
    rw [show g (-2*A*t^2) = p t*t^2 by unfold g p;ring]
    exact mul_nonpos_of_nonpos_of_nonneg lo.le (sq_nonneg t)
  have last : 0 ≤ g 0 := by simp only [g]; nlinarith [mul_pos a (sq_pos_of_pos pos)]
  have cont : Continuous g := by unfold g; fun_prop
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc closed cont.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨first,last⟩)
  refine ⟨u,hu,eq,?_⟩
  rw [abs_of_nonpos hu.2]
  have tiny := mul_lt_mul_of_pos_right hi pos
  unfold q at tiny
  linarith only [tiny,mul_le_mul_of_nonneg_left hu.1 cost]

/-- When arbitrarily small exact repairs may be made and unused energy
can be supplied, the endpoint is excluded from the achievable energies. -/
theorem exact_boundary {S : Set ℝ} (nonempty : S.Nonempty) (lower : BddBelow S)
    (improve : ∀ x ∈ S, ∃ y ∈ S, y<x)
    (pad : ∀ x ∈ S, ∀ y, x≤y → y∈S) :
    S = Ioi (sInf S) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,lt⟩ := improve x hx
    exact lt_of_le_of_lt (csInf_le lower hy) lt
  · intro h
    by_contra no
    have le : x ≤ sInf S := by
      apply le_csInf nonempty
      intro y hy
      exact le_of_not_gt fun lt => no (pad y hy x lt.le)
    exact (show sInf S < x from h).not_ge le

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Remove the pressure-normal direction from a strictly better
competitor. This preserves its positive first variation at a tie. -/
theorem tangent (obs : E →ₗ[ℝ] H) (turn speed : E →ₗ[ℝ] ℝ)
    (base V W : E) (tv : turn V=0) (tw : turn W=0)
    (small : ‖obs W‖ < ‖obs V‖)
    (near : speed base < 0) (tie : speed (base+V)=0) (far : 0 < speed (base+W)) :
    ∃ D : E, turn D=0 ∧ ⟪obs D,obs V⟫_ℝ=0 ∧ 0 < speed D := by
  let a := ⟪obs W,obs V⟫_ℝ / ‖obs V‖^2
  have pos := lt_of_le_of_lt (norm_nonneg _) small
  have below : a<1 := by
    unfold a
    rw [div_lt_one (sq_pos_of_pos pos),sq]
    exact lt_of_le_of_lt (real_inner_le_norm ..)
      (mul_lt_mul_of_pos_right small pos)
  refine ⟨W-a • V,?_,?_,?_⟩
  · simp [tw,tv]
  · rw [map_sub,map_smul,inner_sub_left,real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (sq_pos_of_pos pos).ne').symm
  · rw [map_sub,map_smul,smul_eq_mul]
    rw [map_add] at tie far
    have hv : 0 < speed V := by linarith only [near,tie]
    linarith only [far,tie,mul_lt_mul_of_pos_right below hv]

theorem normalized (V D : H) (nonzero : 0<‖V‖) (ortho : ⟪D,V⟫_ℝ=0) (t : ℝ) :
    ‖V+t • D‖^2 = ‖V‖^2 + t^2*‖D‖^2 ∧
    ‖(‖V‖/‖V+t • D‖) • (V+t • D)‖=‖V‖ := by
  have eq : ‖V+t • D‖^2 = ‖V‖^2 + t^2*‖D‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm,ortho,norm_smul,
        mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  have h : 0 < ‖V+t • D‖^2 := by rw [eq]; positivity
  have p : 0 < ‖V+t • D‖ := by
    exact lt_of_le_of_ne (norm_nonneg _) fun e => by rw [←e] at h;norm_num at h
  refine ⟨eq,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos nonzero p),div_mul_cancel₀ _ p.ne']

/-- The constant in the matched upper example equals the variational
lower constant when the two costs are balanced. -/
theorem balance {a b c h : ℝ} (pos : 0<h) (paid : 0<c)
    (split : a=h^2*b) (identity : c=a+h^2*b) :
    a*b/c^4 = 1/(2*h*c)^2 := by
  have e : c=2*a := by linarith
  field_simp
  rw [e,split]
  ring

#print axioms adjust
#print axioms exact_boundary
#print axioms tangent
#print axioms normalized
#print axioms balance
end RingLab.EnergyLimit
