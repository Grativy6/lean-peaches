import WeightCost
noncomputable section
namespace Window.Beyond.Filtering
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {s t d a b z : ℕ}

def occurs (s t d : ℕ) := ((Ioc s (s+t)).filter (fun n => d∣n)).card

theorem interval_count (s t d : ℕ) : s/d + occurs s t d = (s+t)/d := by
  have split : Ioc 0 (s+t) = Ioc 0 s ∪ Ioc s (s+t) := by
    ext n; simp only [mem_Ioc,mem_union];omega
  have apart : Disjoint ((Ioc 0 s).filter (fun n => d∣n))
      ((Ioc s (s+t)).filter (fun n => d∣n)) := by
    rw [disjoint_left]
    intro n hn ht
    exact (mem_Ioc.mp (mem_filter.mp ht).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hn).1).2
  rw [←Nat.Ioc_filter_dvd_card_eq_div s,←Nat.Ioc_filter_dvd_card_eq_div (s+t),split,
    filter_union,card_union_of_disjoint apart,occurs]

theorem discrepancy (s t : ℕ) (hd : 0<d) :
    |(d:ℚ)*occurs s t d-t| ≤ d := by
  have a := Nat.div_add_mod s d
  have b := Nat.div_add_mod (s+t) d
  rw [←interval_count,mul_add] at b
  have u := Nat.mod_lt (s+t) hd
  have v := Nat.mod_lt s hd
  rw [abs_le,neg_le_sub_iff_le_add,sub_le_iff_le_add]
  constructor <;> exact_mod_cast (by omega)

theorem pair_error (s t : ℕ) (ha : a∈Icc 1 z) (hb : b∈Icc 1 z) :
    (occurs s t (a.lcm b):ℚ)*((a:ℚ)*weight z a*(b*weight z b)) ≤
      t*term z a b+fee z a*fee z b := by
  have rel : (a.gcd b:ℚ)*(a.lcm b:ℚ)=a*b := by exact_mod_cast Nat.gcd_mul_lcm a b
  have pos := Nat.lcm_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  have scaled : (a.lcm b:ℚ)*term z a b=a*weight z a*(b*weight z b) := by
    rw [term]
    calc
      _ = ((a.gcd b:ℚ)*(a.lcm b:ℚ))*weight z a*weight z b := by ring
      _ = _ := by rw [rel];ring
  have err := mul_le_mul_of_nonneg_right (discrepancy s t pos) (abs_nonneg (term z a b))
  have feeEq : (a.lcm b:ℚ)*|term z a b|=fee z a*fee z b := by
    rw [fee,fee,←abs_mul,←scaled,abs_mul,abs_of_nonneg (Nat.cast_nonneg (a.lcm b) : (0:ℚ)≤a.lcm b)]
  rw [←abs_mul,feeEq] at err
  rw [←scaled]
  apply sub_le_iff_le_add'.mp
  rw [show (occurs s t (a.lcm b):ℚ)*((a.lcm b:ℚ)*term z a b)-t*term z a b =
    ((a.lcm b:ℚ)*occurs s t (a.lcm b)-t)*term z a b by ring]
  exact (le_abs_self _).trans err

end Window.Beyond.Filtering
