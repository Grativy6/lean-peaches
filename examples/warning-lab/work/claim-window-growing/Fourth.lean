import CenterWindow
namespace Window.Growing
open Window.K Window.Turn

variable {k n b L g : ℕ} {q x : ℤ}

theorem fourth (hk : 2≤k) (hq : 1≤q)
    (large : threshold k≤x) (paid : 4*q*cost k≤x) :
    4*q*|poly k x-x^k| < x^(k-1) := by
  have hx := (high hk large).2.2
  have ij := (order_bounds hk).1
  have a : 0<4*q := by omega
  apply (mul_lt_mul_of_pos_left (close hk large) a).trans_le
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right paid (pow_nonneg (by omega : 0≤x) _)).trans
  rw [←pow_succ']
  exact pow_le_pow_right₀ hx.le (by omega)

theorem room_front (hk : 2≤k) (e : Front k L n b)
    (large : threshold k≤shift k n) (asked : askHigh k g b≤L) :
    8*(2:ℤ)^g*shift k n ≤ 2^L := by
  have a := upper_shift hk e large
  apply (mul_le_mul_of_nonneg_left a (by positivity : 0≤8*(2:ℤ)^g)).trans
  rw [show (8:ℤ)=2^3 by norm_num,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold askHigh at asked;omega)

theorem round_error (hk : 2≤k) (hx : 1<x) (hq : 1≤q)
    (room : 8*q*x≤2^L)
    (lower : 0≤poly k x-Window.Turn.norm k*2^b)
    (upper : 2^L*(poly k x-Window.Turn.norm k*2^b)<Window.Turn.norm k*2^b)
    (small : 4*q*|poly k x-x^k|<x^(k-1)) :
    4*q*(poly k x-Window.Turn.norm k*2^b)<x^(k-1) := by
  let E := poly k x-Window.Turn.norm k*2^b
  have total : Window.Turn.norm k*2^b ≤ 2*x^k := by
    have a := le_mul_of_one_le_left (abs_nonneg (poly k x-x^k)) (by omega : 1≤4*q)
    have c := pow_le_pow_right₀ hx.le (Nat.sub_le k 1)
    have w := le_abs_self (poly k x-x^k)
    omega
  have alt : (8*q*x)*E < 2*x^k :=
    (mul_le_mul_of_nonneg_right room lower).trans_lt (upper.trans_le total)
  have eq : x^k = x*x^(k-1) := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)]
  apply lt_of_mul_lt_mul_left _ (by omega : 0≤2*x)
  rw [eq] at alt
  change 2*x*(4*q*E)<2*x*x^(k-1)
  linarith only [alt]

theorem half_unit (hk : 2≤k) (e : Front k L n b)
    (late : beginAt k g≤b/k) (asked : askHigh k g b≤L) :
    2*(2:ℤ)^g*|shift k n^k-Window.Turn.norm k*2^b| < shift k n^(k-1) := by
  let x := shift k n
  let q : ℤ := 2^g
  have hq : 1≤q := one_le_pow₀ (by decide : (1:ℤ)≤2)
  obtain ⟨a,p⟩ := large_shift (by omega : 0<k) e late
  have hx : 1<x := (high hk a).2.2
  have small := fourth hk hq a p
  have sz : (2:ℤ)^b ≤ (ways n k:ℤ) := by exact_mod_cast e.reaches
  have com : (ways n k:ℤ) < 2^b+2^(b-L) := by exact_mod_cast e.gap
  have diff : 0≤poly k x-Window.Turn.norm k*2^b := by
    unfold x
    rw [at_center,←mul_sub]
    exact mul_nonneg (norm_pos _).le (sub_nonneg.mpr sz)
  have gap : 2^L*(poly k x-Window.Turn.norm k*2^b) < Window.Turn.norm k*2^b := by
    unfold x
    rw [at_center,←mul_sub,mul_left_comm]
    apply mul_lt_mul_of_pos_left _ (norm_pos _)
    have h := mul_lt_mul_of_pos_left (by linarith : (ways n k:ℤ)-2^b<2^(b-L))
        (by positivity : (0:ℤ)<2^L)
    rwa [←pow_add,Nat.add_sub_of_le e.within] at h
  have v := round_error hk hx hq (room_front hk e a asked) diff gap small
  have tri : |x^k-Window.Turn.norm k*2^b| ≤ |poly k x-x^k|+(poly k x-Window.Turn.norm k*2^b) := by
    rw [←abs_of_nonneg diff,abs_sub_comm (poly k x) (x^k)]
    exact abs_sub_le _ _ _
  have r := mul_le_mul_of_nonneg_left tri (by omega : 0≤4*q)
  change 2*q*|x^k-Window.Turn.norm k*2^b|<x^(k-1)
  change 4*q*|poly k x-x^k|<x^(k-1) at small
  linarith only [r,small,v]

end Window.Growing
