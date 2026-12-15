import TwoBills
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Weighted power moments for the actual signed mixture. The parameter
d is twice the gap between the energy time s and the aperture reading. -/
noncomputable section
namespace RingLab.Aperture
open Real Finset RingLab.Mixture

def node (d u : ℝ) := (u-d)/(u+d)
def atom (d u C : ℝ) (n : ℕ) := C/(u+d)^2 * (node d u)^n

theorem inside {d u : ℝ} (hd : 0<d) (hu : 0<u) : |node d u| < 1 := by
  rw [node,abs_div,abs_of_pos (add_pos hu hd),div_lt_one (add_pos hu hd),abs_lt]
  constructor <;> linarith

private theorem kernel {d u v : ℝ} (hd : 0<d) (hu : 0<u) (hv : 0<v) :
    1 - node d u * node d v = 2*d*(u+v)/((u+d)*(v+d)) := by
  unfold node;field_simp;ring

theorem pair_series {d u v : ℝ} (hd : 0<d) (hu : 0<u) (hv : 0<v) (C D : ℝ) :
    HasSum (fun n : ℕ => 2*π*d^2*((n:ℝ)+1)*atom d u C n*atom d v D n)
      (π*C*D/(2*(u+v)^2)) := by
  have h : ‖node d u*node d v‖ < 1 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _)
      (inside hd hu) (inside hd hv).le
  have a := (hasSum_choose_mul_geometric_of_norm_lt_one 1 h).mul_left
    (2*π*d^2*(C/(u+d)^2)*(D/(v+d)^2))
  rw [kernel hd hu hv,show (1:ℕ)+1 = 2 by rfl] at a
  convert a using 1 <;> try rfl
  · funext n
    simp only [atom, Nat.choose_one_right,Nat.cast_add,Nat.cast_one,mul_pow]
    ring
  · field_simp

theorem read_series {d u : ℝ} (hd : 0<d) (hu : 0<u) (C z : ℝ) :
    HasSum (fun n : ℕ => atom d u C n * (z^n/n.factorial))
      (exp z * ω C (u+d) (2*d*z)) := by
  have e : HasSum (fun n : ℕ => (node d u*z)^n/n.factorial) (exp (node d u*z)) := by
    rw [Real.exp_eq_exp_ℝ];exact NormedSpace.expSeries_div_hasSum_exp _
  have h := e.mul_left (C/(u+d)^2)
  convert h using 1 <;> try rfl
  · funext n; unfold atom; rw [mul_pow]; ring
  · rw [show node d u*z=z+ -(2*d*z)/(u+d) by unfold node;field_simp;ring, exp_add]
    unfold ω; ring

variable {ι : Type} [Fintype ι] (C a : ι → ℝ) {d s : ℝ}

def moment (s d : ℝ) (n : ℕ) :=
  ∑ i, atom d (width (a i) (1/2) s) (C i) n

theorem energy_series (ha : ∀ i, 0<a i) (hs : 0≤s) (hd : 0<d) :
    HasSum (fun n : ℕ => 2*π*d^2*((n:ℝ)+1)*(moment C a s d n)^2)
      (energyAt (g C a (1/2)) s) := by
  have h (i : ι) := positive (ha i) (by norm_num : (0:ℝ)<1/2) hs
  rw [energyAt,dot,energy_pair C a C a _ _ h h]
  have sum := hasSum_sum (s:=univ) fun i _ =>
    hasSum_sum (s:=univ) fun j _ => pair_series hd (h i) (h j) (C i) (C j)
  apply sum.congr_fun
  intro n
  rw [moment, sq (∑ i, atom d (width (a i) (1/2) s) (C i) n),sum_mul_sum]
  simp only [Finset.mul_sum,mul_assoc]

theorem observe_series (ha : ∀ i, 0<a i) (hs : 0≤s) (hd : 0<d) (z : ℝ) :
    HasSum (fun n : ℕ => moment C a s d n*(z^n/n.factorial))
      (exp z * g C a (1/2) (s+d/2) (2*d*z)) := by
  have h (i : ι) := positive (ha i) (by norm_num : (0:ℝ)<1/2) hs
  have sum := hasSum_sum (s:=univ) fun i _ => read_series hd (h i) (C i) z
  rw [g,mul_sum]
  have same (i : ι) : width (a i) (1/2) (s+d/2) = width (a i) (1/2) s + d := by
    unfold width; ring
  simp_rw [same]
  exact sum.congr_fun fun n => by simp [moment,Finset.sum_mul]

theorem split_probe (c r : ℝ) (hr : r ≠ 0) :
    (V C a (1/2) c r 0 - V C a (1/2) c (-r) 0)/(2*r) = g C a (1/2) c (r^2) := by
  simp only [V,neg_sq,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
  field_simp
  ring

#print axioms energy_series
#print axioms observe_series
#print axioms split_probe
end RingLab.Aperture
