import PriorPiece
import Mathlib.Data.Nat.Choose.Vandermonde
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {u t g d a i n x y : ℕ}

theorem swallowed (hi : a < 2^(g+1)) (pos : 0 < a) (n : ℕ) :
    (n:R) ∣ 2^g * (n.choose a : R) := by
  by_cases nz : n=0
  · subst n;simp [Nat.choose_eq_zero_of_lt pos]
  have e := Nat.add_one_mul_choose_eq (n-1) (a-1)
  rw [Nat.sub_add_cancel (by omega : 1≤n), Nat.sub_add_cancel pos] at e
  obtain ⟨v,f⟩ := small_dvd a g fun h => hi.not_ge (Nat.le_of_dvd pos h)
  refine ⟨v*((n-1).choose (a-1):R),?_⟩
  have w := congrArg (fun b : ℕ => (b:R)) e
  simp only [Nat.cast_mul] at w
  rw [f]
  linear_combination -v*w

theorem shift_up (hi : a < 2^(g+1)) (h y : ℕ) :
    (h:R)∣ 2^g*(((h+y).choose a:R)-y.choose a) := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ',Nat.choose_zero_right,one_mul,Nat.sub_zero,
    Nat.cast_add,add_sub_cancel_right,Nat.cast_sum,Finset.mul_sum]
  apply Finset.dvd_sum
  intro j hj
  have e := mem_range.mp hj
  rw [Nat.cast_mul,←mul_assoc]
  exact dvd_mul_of_dvd_left (swallowed (by omega : j+1<2^(g+1)) (Nat.succ_pos j) h) _

theorem shift_choose (hi : a < 2^(g+1)) (x y : ℕ) :
    (x:R)-y ∣ 2^g*((x.choose a:R)-y.choose a) := by
  rcases le_total y x with l|l
  · have e := shift_up hi (x-y) y
    rwa [Nat.sub_add_cancel l,Nat.cast_sub l] at e
  · have e := shift_up hi (y-x) x
    rw [Nat.sub_add_cancel l,Nat.cast_sub l] at e
    rwa [←neg_sub (y:R) x,←neg_sub (y.choose a:R) (x.choose a:R),mul_neg,neg_dvd,dvd_neg]

theorem shift_signed (hi : a < 2^(g+1)) (px : 0 < x) (py : 0 < y) :
    (x:R)-y ∣ 2^g*(signed (x-1) a-signed (y-1) a) := by
  have h := shift_choose hi (x-1) (y-1)
  rw [Nat.cast_sub px,Nat.cast_sub py,sub_sub_sub_cancel_right] at h
  rw [signed,signed,←mul_sub,mul_left_comm]
  exact dvd_mul_of_dvd_right h _

theorem past_high (lo : 3≤u) (d : ℕ) (ox : Odd x) :
    (2:R)^(2*u-2) ∣ past u d x := by
  apply Finset.dvd_sum
  exact fun a _ => dvd_mul_of_dvd_right (whole_high lo a ox) _

-- Only indices strictly below d pay for variation of the earlier blocks.
theorem past_error (lo : 3≤u) (bound : d≤2^(g+1)) (ox : Odd x) (oy : Odd y)
    (C : R) (D E : ℕ) (hc : (2:R)^D∣C)
    (cheap : E≤2*u-3) (cost : E+g≤2*u-2+D) :
    (2:R)^E*((x:R)-y) ∣ C*(past u d x-past u d y) := by
  rw [past,past,←sum_sub_distrib,Finset.mul_sum]
  apply Finset.dvd_sum
  intro a ha
  let vx := signed (x-1) a
  let vy := signed (y-1) a
  have sh := shift_signed ((mem_range.mp ha).trans_le bound) ox.pos oy.pos
  have f : (2:R)^E*((x:R)-y) ∣ whole u a x-whole u a y :=
    dvd_trans (mul_dvd_mul_right (pow_dvd_pow _ cheap) _) (whole_shift lo a ox oy)
  have deep : (2:R)^g*2^E∣C*whole u a x := by
    rw [←pow_add,add_comm]
    apply dvd_trans (pow_dvd_pow _ cost)
    rw [pow_add,mul_comm]
    exact mul_dvd_mul hc (whole_high lo _ ox)
  obtain ⟨z,hz⟩ := deep
  obtain ⟨b,hb⟩ := sh
  have v : (2:R)^E*((x:R)-y) ∣ C*whole u a x*(vx-vy) := by
    refine ⟨z*b,?_⟩
    unfold vx vy
    rw [hz]
    linear_combination 2^E*z*hb
  rw [show C*(signed (x-1) a*whole u a x-signed (y-1) a*whole u a y) =
    C*whole u a x*(vx-vy)+C*vy*(whole u a x-whole u a y) by unfold vx vy;ring]
  exact dvd_add v (dvd_mul_of_dvd_right f _)

end Window.Many
