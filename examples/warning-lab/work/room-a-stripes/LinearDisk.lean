import StripeRoots
import OrderTwo

noncomputable section
namespace Stripes.Tree
open Polynomial

def Affine (f : ℤ[X]) : Prop :=
  ∃ a b : ℤ, ∃ g : ℤ[X], ¬ 2 ∣ b ∧ f=C a+C b*X+C 2*g

theorem affine_of_degree {f : ℤ[X]} (nz : f.map red ≠ 0)
    (deg : (f.map red).natDegree=1) : Affine f := by
  have high : C 2 ∣ f - (C (f.coeff 0)+C (f.coeff 1)*X) := by
    apply (binary_zero _).mp
    rw [Polynomial.map_sub,sub_eq_zero]
    ext i
    rw [coeff_map,coeff_map,coeff_add,coeff_C,coeff_C_mul,coeff_X]
    cases i with
    | zero => simp
    | succ i =>
      cases i with
      | zero => simp
      | succ i =>
        have h := coeff_eq_zero_of_natDegree_lt (p:=f.map red) (by omega : (f.map red).natDegree < i+2)
        rw [coeff_map] at h
        rw [h]
        simp
  obtain ⟨g,eq⟩ := high
  exact ⟨_,_,g,leading_unit nz deg,sub_eq_iff_eq_add'.mp eq⟩

theorem Affine.slope {f : ℤ[X]} (h : Affine f) (x : ℤ) :
    ¬ 2 ∣ f.derivative.eval x := by
  obtain ⟨a,b,g,odd,rfl⟩ := h
  simp only [derivative_add,derivative_mul,derivative_C,derivative_X,zero_mul,mul_one,
    zero_add,eval_add,eval_mul,eval_C]
  omega

theorem Affine.reflects {f : ℤ[X]} (h : Affine f) {x y : ℤ} {b : ℕ}
    (dv : (2:ℤ)^b ∣ f.eval x - f.eval y) : (2:ℤ)^b ∣ x-y := by
  obtain ⟨a,z,g,odd,rfl⟩ := h
  obtain ⟨r,eq⟩ := sub_dvd_eval_sub x y g
  have diff : (C a + C z*X+C 2*g).eval x - (C a + C z*X+C 2*g).eval y =
      (z+2*r)*(x-y) := by
    simp only [eval_add,eval_mul,eval_C,eval_X]
    linear_combination 2*eq
  rw [diff] at dv
  exact (OrderTwo.unit (show ¬2 ∣ z+2*r by omega)).cancel_lower
    (by simpa using dv : (2:ℤ)^(0+b) ∣ (z+2*r)*(x-y))

theorem Affine.mod_four {f : ℤ[X]} (h : Affine f) :
    ∃ n : ℕ, (2:ℤ)^(1+1) ∣ f.eval (n:ℤ) := by
  obtain ⟨a,b,g,odd,rfl⟩ := h
  let n : ℕ := if 2 ∣ a then 0 else 1
  have even : 2 ∣ a+b*(n:ℤ) := by unfold n;split <;> simp <;> omega
  have dv := sub_dvd_eval_sub ((n:ℤ)+2) (n:ℤ) g
  rw [add_sub_cancel_left] at dv
  by_cases q : 4 ∣ a+b*(n:ℤ)+2*g.eval (n:ℤ)
  · refine ⟨n,?_⟩
    simpa only [eval_add,eval_mul,eval_C,eval_X,show (2:ℤ)^(1+1)=4 by decide] using q
  · refine ⟨n+2,?_⟩
    simp only [eval_add,eval_mul,eval_C,eval_X,Nat.cast_add,Nat.cast_ofNat,mul_add]
    norm_num
    omega

theorem linear_root {f : ℤ[X]} (deg : degree2 f=1) :
    ∃ z : D, (f.map up).eval z=0 := by
  have nz : f ≠ 0 := by intro eq;rw [eq,degree2_zero] at deg;contradiction
  obtain ⟨v,g,eq,unit,h⟩ := degree2_spec nz
  have af := affine_of_degree unit (h.trans deg)
  obtain ⟨n,hit⟩ := af.mod_four
  obtain ⟨z,root,_⟩ := Window.Roots.nearby (q:=1) (x:=n) hit (by simpa using af.slope n)
  refine ⟨z,?_⟩
  rw [aeval_def,← eval_map] at root
  rw [eq,Polynomial.map_mul,eval_mul]
  exact mul_eq_zero_of_right _ root

end Stripes.Tree
