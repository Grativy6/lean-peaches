import TailControl
namespace Window.Turn

def lead (k : ℕ) := coeff k (start k)
def cost (k : ℕ) := 2*|lead k|

theorem order_bounds {k : ℕ} (lo : 2≤k) : 2≤start k ∧ start k≤k :=
  ⟨by unfold start;split <;> decide,(first_nonzero lo).1⟩

theorem high {k : ℕ} {x : ℤ} (lo : 2≤k) (hi : threshold k≤x) :
    0 < |lead k| ∧ cost k<x ∧ 1<x := by
  have s := scale_strict (by omega : 0<k)
  have p := scale_le (by omega : 0<k)
  have u := head_le (by omega : 0<k)
  unfold threshold at hi
  exact ⟨abs_pos.mpr (first_nonzero lo).2.1,by unfold cost lead;omega,by omega⟩

-- The sign and size are controlled together. The relative error in
-- the first surviving correction is at most one quarter.
theorem estimate {k : ℕ} {x : ℤ} (lo : 2≤k) (hi : threshold k≤x) :
    let t := x^(k-start k)
    3*(|lead k| * t) ≤ 4*|residual k x| ∧ 4*|residual k x| ≤ 5*(|lead k| * t) ∧
    (0<residual k x ↔ k≤23) ∧ (residual k x<0 ↔ 23<k) := by
  obtain ⟨a,_,large⟩ := high lo hi
  have small' := small lo hi
  let t := x^(k-start k)
  have tp : 0<t := pow_pos (by omega) _
  have h : 4*|residual k x-lead k*t| ≤ t := small'
  have rate : t ≤ |lead k| * t := le_mul_of_one_le_left tp.le (by omega)
  have sign : 0<lead k ↔ k≤23 := (first_nonzero lo).2.2.2
  have p : |lead k*t|=|lead k| * t := by rw [abs_mul,abs_of_pos tp]
  have u := le_abs_self (residual k x-lead k*t)
  have v := neg_le_abs (residual k x-lead k*t)
  dsimp [t] at h tp u v rate p
  rcases lt_or_gt_of_ne (abs_pos.mp a) with l|r
  · rw [abs_of_neg (mul_neg_of_neg_of_pos l tp)] at p
    rcases le_total (residual k x) 0 with low|low
    · rw [abs_of_nonpos low]
      omega
    rw [abs_of_nonneg low]
    omega
  · rw [abs_of_pos (mul_pos r tp)] at p
    rcases le_total (residual k x) 0 with low|low
    · rw [abs_of_nonpos low]
      omega
    rw [abs_of_nonneg low]
    omega

theorem close {k : ℕ} {x : ℤ} (lo : 2≤k) (hi : threshold k≤x) :
    |residual k x| < cost k*x^(k-start k) := by
  have h := (estimate lo hi).2.1
  obtain ⟨a,_,large⟩ := high lo hi
  have p := mul_pos a (pow_pos (by omega : 0<x) (k-start k))
  rw [cost,mul_assoc]
  omega

theorem power_step {k : ℕ} (lo : 0<k) {x y : ℤ} (pos : 0≤x) (lt : x<y) :
    y^(k-1) ≤ y^k-x^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,pow_succ,pow_succ]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos lt.le j) pos
  have g := mul_le_mul_of_nonneg_left (show x+1≤y by omega) (pow_nonneg (pos.trans lt.le) j)
  linarith

theorem nearest {k : ℕ} {x : ℤ} (lo : 2≤k) (hi : threshold k≤x) :
    (x-1)^k < poly k x ∧ poly k x < (x+1)^k ∧
      (x^k < poly k x ↔ k≤23) ∧ (poly k x < x^k ↔ 23<k) := by
  obtain ⟨a,b,p⟩ := high lo hi
  have d := close lo hi
  have e := (estimate lo hi).2.2
  have order := order_bounds lo
  have strict : |residual k x| < x^(k-1) := by
    apply d.trans_le
    apply le_trans (mul_le_mul_of_nonneg_right b.le (pow_nonneg (by omega) _))
    rw [←pow_succ']
    exact pow_le_pow_right₀ p.le (by omega)
  have s := power_step (by omega : 0<k) (show 0≤x-1 by omega) (show x-1<x by omega)
  have u := power_step (by omega : 0<k) (show 0≤x by omega) (show x<x+1 by omega)
  have f := pow_le_pow_left₀ (show 0≤x by omega) (show x≤x+1 by omega) (k-1)
  rw [abs_lt] at strict
  unfold residual at strict e
  omega

end Window.Turn
