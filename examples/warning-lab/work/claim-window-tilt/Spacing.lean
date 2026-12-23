import NoDoubling
namespace Window.Turn
open Window.K Window.Warning

theorem units {k : ℕ} {q x y : ℤ} (lo : 2≤k)
    (hx : threshold k≤x) (hy : threshold k≤y) (big : 2≤q)
    (same : poly k y=q^k*poly k x) :
    (q*x)^(start k-1) < cost k*q^start k := by
  obtain ⟨nz,_,px⟩ := high lo hx
  have py := (high lo hy).2.2
  have qp : 0<q := by omega
  have p : 0<q*x := mul_pos qp (by omega)
  have rate := order_bounds lo
  have jump := relative lo hx hy big same
  have a : |poly k y-(q*x)^k| < cost k*q^start k*(q*x)^(k-start k) := by
    rw [same,mul_pow,←mul_sub,abs_mul,abs_of_pos (pow_pos qp _)]
    apply (mul_lt_mul_of_pos_left (close lo hx) (pow_pos qp k)).trans_eq
    rw [mul_left_comm (q^k),pay_power lo,mul_assoc]
  have cp : 0<cost k*q^start k := mul_pos (by unfold cost;omega) (pow_pos qp _)
  have e : k-1=(start k-1)+(k-start k) := by omega
  rcases le_or_gt k 23 with small|large
  · have lt := jump.1.mpr small
    have l := power_step (by omega : 0<k) p.le lt
    have hi := (nearest lo hy).2.2.1.mpr small
    have u : y^(k-1) < cost k*q^start k*(q*x)^(k-start k) :=
      lt_of_le_of_lt l (by have := (abs_lt.mp a).2;omega)
    have w := u.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le lt.le _) cp.le)
    rw [e,pow_add] at w
    exact (pow_le_pow_left₀ p.le lt.le _).trans_lt
      (lt_of_mul_lt_mul_right w (pow_nonneg (by omega) _))
  · have lt := jump.2.mpr large
    have l := power_step (by omega : 0<k) (by omega : 0≤y) lt
    have hi := (nearest lo hy).2.2.2.mpr large
    have w : (q*x)^(k-1) < cost k*q^start k*(q*x)^(k-start k) :=
      lt_of_le_of_lt l (by have := (abs_lt.mp a).1;omega)
    rw [e,pow_add] at w
    exact lt_of_mul_lt_mul_right w (pow_nonneg p.le _)

theorem separation {k : ℕ} {q x y : ℤ} (lo : 2≤k)
    (hx : threshold k≤x) (hy : threshold k≤y) (big : 2≤q)
    (same : poly k y=q^k*poly k x) :
    x^(start k-1)<cost k*q ∧ x^start k < 2*cost k*y := by
  have h := units lo hx hy big same
  have p : 0<q := by omega
  have e := (order_bounds lo).1
  have r : q^start k=q*q^(start k-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  rw [mul_pow,r,←mul_assoc,mul_comm (cost k*q)] at h
  have dist := lt_of_mul_lt_mul_left h (pow_nonneg p.le _)
  obtain ⟨a,_,px⟩ := high lo hx
  have py := (high lo hy).2.2
  have h₁ := (nearest lo hx).1
  have h₂ := (nearest lo hy).2.1
  have b := mul_lt_mul_of_pos_left h₁ (pow_pos p k)
  rw [←same,←mul_pow] at b
  have at_least : q*(x-1)<y+1 := (pow_lt_pow_iff_left₀
    (mul_nonneg p.le (by omega)) (by omega) (by omega : k≠0)).mp (b.trans h₂)
  have d : q*x ≤ 2*y := by
    have u := mul_le_mul_of_nonneg_left (by omega : x≤2*(x-1)) p.le
    have v : q*(x-1)≤y := by omega
    linarith only [u,v]
  refine ⟨dist,?_⟩
  calc
    _ = x^(start k-1)*x := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    _ < cost k*q*x := mul_lt_mul_of_pos_right dist (by omega)
    _ = cost k*(q*x) := by ring
    _ ≤ cost k*(2*y) := mul_le_mul_of_nonneg_left d (by unfold cost;omega)
    _ = _ := by ring

end Window.Turn
