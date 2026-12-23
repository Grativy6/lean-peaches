import Needed
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {n k t u v a m : ℕ}

/-- Increasing the row by a factor of u/v increases its outer coefficient
    by at least the kth power of that factor. -/
theorem stretch (le : v≤u) (pos : 0<v) (room : k≤m) (rad : m*u≤n*v) :
    m.choose k * u^k ≤ n.choose k * v^k := by
  induction k generalizing m n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    have nz : n≠0 := by intro e;rw [e,zero_mul,Nat.succ_mul] at rad;omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have small : m*u≤n*v := by rw [Nat.succ_mul,Nat.succ_mul] at rad;omega
    have r := Nat.mul_le_mul rad (ih (by omega) small)
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    simp only [Nat.succ_eq_add_one]
    rw [pow_succ,pow_succ]
    calc
      _ = ((m+1).choose (k+1)*(k+1))*u*u^k := by ring
      _ = (m+1)*u*(m.choose k*u^k) := by rw [←Nat.add_one_mul_choose_eq];ring
      _ ≤ (n+1)*v*(n.choose k*v^k) := r
      _ = ((n+1).choose (k+1)*(k+1))*v*v^k := by rw [←Nat.add_one_mul_choose_eq];ring
      _ = _ := by ring

theorem six (le : 20≤k) : 6^k≤(3*k).choose k := by
  induction k,le using Nat.le_induction with
  | base =>
    rw [←standard_choose,←show (along (3*20) 20).1 = choose (3*20) 20 by rw [along_exact]]
    decide +kernel
  | succ k hl ih =>
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 6 ih).trans (step6 _ (by omega))

theorem short_floor (big : 20≤k) (fit : 3*k≤n) (q : n.choose k ≤ 2^a) :
    18*k≤7*a := by
  have l := (six big).trans ((Nat.choose_le_choose k fit).trans q)
  have t := (Nat.pow_le_pow_left l 7)
  rw [←pow_mul,←pow_mul,mul_comm k 7,mul_comm a 7,pow_mul 6] at t
  apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
  rw [pow_mul (2:ℕ) 18]
  exact (Nat.pow_le_pow_left (by decide) _).trans t

theorem wide_floor (big : 20≤k) (ge : 2≤t) (fit : 2^t*k≤n) (q : n.choose k ≤ 2^a) :
    (t+1)*k≤a := by
  have cmp : 3*k*2^t≤n*3 := by
    rw [mul_assoc,mul_comm k _,mul_comm n];exact Nat.mul_le_mul_left _ fit
  have lo : 3≤2^t := by
    have e := Nat.pow_le_pow_right (by decide : 0<2) ge;omega
  have bound := stretch lo (by decide) (by omega : k≤3*k) cmp
  have endpt := (Nat.mul_le_mul_right _ (six big)).trans
    (bound.trans (Nat.mul_le_mul_right _ q))
  apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0<3^k by positivity)
  rw [←mul_pow] at endpt
  rw [pow_mul,pow_succ,←mul_pow,show 2^t*2*3=6*2^t by ring]
  exact endpt

end Window.FactorGap
