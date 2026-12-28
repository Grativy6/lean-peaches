import SixSimple
noncomputable section
namespace Six
open Polynomial
local notation "D" => ℤ_[2]

def lifted : ℤ[X] := 2*(X*(2*X-1))^3+X+1
def ypoly (y : D) := 2*(y*(2*y-1))^3+y+1

theorem at_y (x : D) : aeval x lifted=ypoly x := by
  simp [lifted,ypoly,_root_.map_ofNat]

theorem scaled (x : D) : g (2*x)=4*ypoly x := by
  unfold g ypoly
  ring

theorem root_y : ∃! x, ypoly x=0 := by
  have u : ‖(19:D)‖=1 := by
    have h := PadicInt.norm_int_lt_one_iff_dvd (p:=2) 19
    norm_num at h
    exact h
  have v : ‖(4:D)‖<1 := by
    have h := (PadicInt.norm_int_lt_one_iff_dvd (p:=2) 4).mpr (by norm_num)
    norm_num at h
    exact h
  have step : aeval (1:D) lifted=4 := by rw [at_y];unfold ypoly;ring
  have deriv : aeval (1:D) lifted.derivative=19 := by
    unfold lifted
    simp only [derivative_add,derivative_mul,derivative_sub,derivative_pow,derivative_one,
      derivative_ofNat,derivative_X]
    norm_num [_root_.map_ofNat]
  have h : ‖aeval (1:D) lifted‖ < ‖aeval (1:D) lifted.derivative‖^2 := by
    rw [step,deriv,u,one_pow]
    exact v
  obtain ⟨z,root,_,_,only⟩ := hensels_lemma h
  refine ⟨z,(at_y z).symm.trans root,?_⟩
  intro y hy
  apply only y ((at_y y).trans hy)
  rw [deriv,u,PadicInt.norm_lt_one_iff_dvd]
  norm_num
  refine ⟨-((y*(2*y-1))^3+1),?_⟩
  unfold ypoly at hy
  linear_combination hy

theorem even_x (x : D) (hit : g x=0) : ∃ y : D, x=2*y := by
  have base : ∀ t : ZMod 2, t*(t-1)=0 := by decide
  have div : ((2:ℕ):D) ∣ x*(x-1) := by
    rw [←Ideal.mem_span_singleton,←PadicInt.maximalIdeal_eq_span_p,
      ←PadicInt.ker_toZMod,RingHom.mem_ker]
    simpa using base (PadicInt.toZMod x)
  norm_num at div
  obtain ⟨t,eq⟩ := div
  unfold g at hit
  rw [eq] at hit
  refine ⟨-(2*t^3+1),?_⟩
  apply mul_left_cancel₀ (show (2:D)≠0 by norm_num)
  linear_combination hit

theorem exactly_one : ∃! x : D, g x=0 := by
  obtain ⟨z,root,only⟩ := root_y
  refine ⟨2*z,by change g (2*z)=0;rw [scaled,root,mul_zero],?_⟩
  intro x eq
  obtain ⟨t,rfl⟩ := even_x x eq
  rw [scaled] at eq
  rw [only t ((mul_eq_zero.mp eq).resolve_left (by norm_num))]

open scoped Classical in
theorem single : (test D).roots.toFinset.card=1 := by
  obtain ⟨z,h,uniq⟩ := exactly_one
  have nz : test D≠0 := by intro e;have := degree (R:=D);rw [e,natDegree_zero] at this;omega
  have e : (test D).roots.toFinset={z} := by
    ext x
    rw [Multiset.mem_toFinset,mem_roots nz,Finset.mem_singleton]
    have eq : IsRoot (test D) x ↔ g x=0 := by simp [IsRoot,test,g]
    rw [eq]
    exact ⟨uniq x,fun m => m.symm ▸ h⟩
  rw [e,Finset.card_singleton]

end Six
