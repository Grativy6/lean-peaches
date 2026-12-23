import Direction
namespace Window.Turn

theorem pay_power {q x : ℤ} {k : ℕ} (lo : 2≤k) :
    q^k * x^(k-start k) = q^start k * (q*x)^(k-start k) := by
  rw [mul_pow,←mul_assoc,←pow_add,Nat.add_sub_of_le (order_bounds lo).2]

-- Exact scaling of the center is impossible for a large pair.
-- This includes odd k, where parity alone cannot exclude equality.
theorem no_doubling {k : ℕ} {q x : ℤ} (lo : 2≤k) (hi : threshold k≤x) (big : 2≤q) :
    poly k (q*x) ≠ q^k * poly k x := by
  intro same
  obtain ⟨a,_,p⟩ := high lo hi
  have h : threshold k≤q*x :=
    hi.trans (le_mul_of_one_le_left (by omega) (by omega))
  have nz : 0<q := by omega
  have av : 0 < |lead k| * (q*x)^(k-start k) := mul_pos a (pow_pos (mul_pos nz (by omega)) _)
  have low := mul_le_mul_of_nonneg_left (estimate lo hi).1 (pow_nonneg nz.le k)
  have top := (estimate lo h).2.1
  have eq : residual k (q*x)=q^k*residual k x := by
    rw [residual,residual,same,mul_pow,mul_sub]
  rw [eq,abs_mul,abs_of_pos (pow_pos nz _)] at top
  rw [mul_left_comm (q^k) 3,mul_left_comm (q^k) |lead k|,pay_power lo,
    mul_left_comm |lead k| (q^start k),mul_left_comm (q^k) 4] at low
  have lb : (4:ℤ)≤q^start k := by
    have t := pow_le_pow_right₀ (show 1≤q by omega) (order_bounds lo).1
    exact (show (4:ℤ)≤q^2 by nlinarith).trans t
  have next := mul_le_mul_of_nonneg_right lb av.le
  omega

theorem relative {k : ℕ} {q x y : ℤ} (lo : 2≤k)
    (hx : threshold k≤x) (hy : threshold k≤y) (big : 2≤q)
    (same : poly k y=q^k*poly k x) :
    (y>q*x ↔ k≤23) ∧ (y<q*x ↔ 23<k) := by
  have a := nearest lo hx
  have b := nearest lo hy
  have px := (high lo hx).2.2
  have py := (high lo hy).2.2
  have pos : 0<q := by omega
  have p : 0<q*x := mul_pos pos (by omega)
  have n : y≠q*x := by
    rintro rfl
    exact no_doubling lo hx big same
  rcases le_or_gt k 23 with small|large
  · have e := mul_lt_mul_of_pos_left (a.2.2.1.mpr small) (pow_pos pos k)
    rw [←same,←mul_pow] at e
    have l : q*x<y+1 := (pow_lt_pow_iff_left₀ p.le (by omega) (by omega : k≠0)).mp
      (e.trans b.2.1)
    omega
  · have e := mul_lt_mul_of_pos_left (a.2.2.2.mpr large) (pow_pos pos k)
    rw [←same,←mul_pow] at e
    have l : y-1<q*x := (pow_lt_pow_iff_left₀ (by omega) p.le (by omega : k≠0)).mp
      (b.1.trans e)
    omega

end Window.Turn
