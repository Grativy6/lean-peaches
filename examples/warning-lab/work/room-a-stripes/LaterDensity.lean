import LaterTail

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

open Filter Topology

theorem density :
    Tendsto (fun X => ((longCount X).card:ℝ)/X) atTop (𝓝 total) := by
  have top : Tendsto stop atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [(tendsto_atTop.mp Density.bits_top) n] with x hx
    unfold stop
    omega
  have main : Tendsto (fun X => through (stop X)) atTop (𝓝 total) :=
    (tendsto_atTop_ciSup monotone bounded).comp top
  have small : Tendsto (fun X : ℕ => 48*((Density.bits X:ℝ)/X)) atTop (𝓝 0) := by
    simpa using (Density.power_over_input 1).const_mul 48
  have diff : Tendsto (fun X => ((longCount X).card:ℝ)/X-through (stop X)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun X => abs_nonneg _)) ?_ small
    filter_upwards [eventually_gt_atTop 0] with X pos
    have big : (0:ℝ)<X := by exact_mod_cast pos
    rw [Function.comp_apply,← mul_div_cancel_left₀ (through (stop X)) big.ne',
      ← sub_div,abs_div,abs_of_pos big,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (discrepancy X) big.le
  simpa using diff.add main

def weight (b i : ℕ) := b*rest i

theorem scaled (b N : ℕ) :
    RunMass.amount (window N) (weight b) price=b*through N := by
  rw [RunMass.amount,through,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [weight,gain,Nat.cast_mul,mul_div_assoc]

theorem spacing (old : 24*b+16 ≤ N) :
    (∑ i ∈ window N, weight b i)+b < 2^(N+37) := by
  have bound := sum_le_card_nsmul (window N) (weight b) (b*4)
    (fun i _ => Nat.mul_le_mul_left b (sizes i).2)
  rw [window,Nat.card_Ico,smul_eq_mul] at bound
  have budget := bound.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have short : 6*N*(b*4)+b ≤ N^3 := by
    have le := Nat.mul_le_mul_left N old
    have big : N^2 ≤ N^3 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith only [le,big,old]
  have upper := short.trans_lt (RunMass.cubic (by omega))
  exact lt_of_le_of_lt (Nat.add_le_add_right budget _) (upper.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem tiny_aux {s v : ℕ} (bound : s+b < v) :
    2^s*((b:ℝ)*(1/2^v)) < 1 := by
  rw [mul_one_div,← mul_div_assoc,div_lt_one (by positivity)]
  have cap : (b:ℝ) ≤ 2^b := by exact_mod_cast (Nat.lt_two_pow_self (n:=b)).le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left cap (by positivity))
  rw [← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) bound

theorem tiny (old : 24*b+16 ≤ N) :
    2^(∑ i ∈ window N, weight b i)*((b:ℝ)*tail N) < 1 := by
  have bound := spacing old
  rw [tail]
  rw [Nat.add_comm N 37] at bound
  exact tiny_aux (s:=∑ i ∈ window N, weight b i) (v:=2^(37+N)) (b:=b) bound

theorem separate_ratio {R : ℝ} (num : ℤ) (pos : 0 < b)
    (lo : through N < total) (hi : total ≤ through N+R)
    (far : 2^(∑ i ∈ window N, weight b i)*((b:ℝ)*R) < 1) :
    total ≠ (num:ℝ)/b := by
  intro eq
  have bp : (0:ℝ) < b := by exact_mod_cast pos
  have same : (num:ℝ)=b*total := by rw [eq,mul_div_cancel₀ _ bp.ne']
  have below : RunMass.amount (window N) (weight b) price < (num:ℝ) := by
    rw [scaled,same]
    exact mul_lt_mul_of_pos_left lo bp
  have limit : (num:ℝ)-RunMass.amount (window N) (weight b) price ≤ b*R := by
    rw [scaled,same,← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hi) bp.le
  exact (not_le.mpr far) ((RunMass.dyadic_space _ _ _ below).trans
    (mul_le_mul_of_nonneg_left limit (by positivity)))

theorem excludes (num : ℤ) (pos : 0 < b) (old : 24*b+16 ≤ N) :
    total ≠ (num:ℝ)/b := by
  obtain ⟨lo,hi⟩ := enclosure (by omega : 1 ≤ N)
  exact separate_ratio num pos lo hi (tiny old)

theorem irrational : Irrational total := by
  rintro ⟨q,eq⟩
  exact excludes q.num q.den_pos le_rfl (eq.symm.trans (Rat.cast_def q))

end Stripes.Share
