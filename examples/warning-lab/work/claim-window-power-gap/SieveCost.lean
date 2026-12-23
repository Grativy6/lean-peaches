import Pooled
import PriceTag
noncomputable section
namespace Window.PowerGap
open Finset Window.Beyond.Filtering

variable {n k z E a b X Y R : ℕ}

theorem one_price (cut : k≤n) (lo : 0<X) (reg : regular n k X Y z E)
    (ha : a∈Icc 1 z) (hb : b∈Icc 1 z) :
    (E:ℚ) * weighted n k X Y z a b ≤
      ((E:ℚ)*ideal k X Y)*term z a b + k*(fee z a*fee z b) := by
  have pa : 0<a := (mem_Icc.mp ha).1
  have pb : 0<b := (mem_Icc.mp hb).1
  have size : a.lcm b ≤ z^2 := by
    rw [sq];exact (Nat.lcm_le_mul pa pb).trans (Nat.mul_le_mul
      (mem_Icc.mp ha).2 (mem_Icc.mp hb).2)
  have pos := Nat.lcm_pos pa pb
  have g : (a.gcd b:ℚ)*(a.lcm b:ℚ)=a*b := by exact_mod_cast Nat.gcd_mul_lcm a b
  let K := (a:ℚ)*weight z a*(b*weight z b)
  have eq : K = (a.lcm b:ℚ)*term z a b := by
    rw [term]
    calc
      _ = ((a:ℚ)*b)*weight z a*weight z b := by unfold K;ring
      _ = _ := by rw [←g];ring
  have shift : ideal k X Y/(a.lcm b)*K = ideal k X Y*term z a b := by
    rw [eq,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have bad := pooled_error cut lo reg pos size
  rw [weighted,fee,fee,←abs_mul]
  change (E:ℚ)*(readings n k (a.lcm b) X Y*K) ≤
    (E:ℚ)*ideal k X Y*term z a b + k*|K|
  apply sub_le_iff_le_add'.mp
  rw [mul_assoc _ (ideal _ _ _),←shift,←mul_sub,←sub_mul]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(E:ℚ)),abs_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right bad (abs_nonneg _)

theorem total_cost (cut : k≤n) (lo : 0<X) (reg : regular n k X Y z E) :
    (E:ℚ)*blockScore n k X Y z ≤
      ((E:ℚ)*ideal k X Y)*mass z + k*(∑ a∈Icc 1 z,fee z a)^2 := by
  have price := main_bound z
  have nonneg : 0≤(E:ℚ)*ideal k X Y := by unfold ideal;positivity
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left price nonneg) _)
  rw [collect,pow_two (∑ a∈Icc 1 z,fee z a),sum_mul_sum]
  simp only [mul_sum,←sum_add_distrib]
  exact sum_le_sum (fun _ ha => sum_le_sum (fun _ hb => one_price cut lo reg ha hb))

theorem affordable (cut : k≤n) (lo : 0<X) (tag : PriceTag z E R)
    (reg : regular n k X Y z E) :
    blockScore n k X Y z ≤ ideal k X Y*mass z + k := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast tag.cap : (0:ℚ)<E)
  apply (total_cost cut lo reg).trans
  rw [mul_add,←mul_assoc,mul_comm _ (k:ℚ)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left tag.fee_bound (Nat.cast_nonneg _)) _

end Window.PowerGap
