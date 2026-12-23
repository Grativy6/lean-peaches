import Differences
namespace Window.Difference
open Window.K Window.Warning Window.Cover

theorem even_depth {k b d r : ℕ} (pos : 2≤k) (even : Even k) (pb : 0<b)
    (h : Forces (Slice k b 0) d r) : b+1 ≤ d*(k-1) := by
  obtain ⟨fin,prev⟩ := two_constraints (by omega) (forced h)
  by_contra! bad
  have dp : 0 < d := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,zero_mul] at fin
    omega
  have small := dvd_trans (pow_dvd_pow (2:ℤ)
    (show d*(k-1)+1 ≤ b+1 by omega)) prev
  rw [pow_succ,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^(d*(k-1)) ≠ 0)] at small
  obtain ⟨u,ue⟩ := small
  obtain ⟨j,eq⟩ := even
  obtain ⟨e,ee⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
  rw [eq,ee,pow_succ,Nat.cast_add] at ue
  have strange : 1 = 2 * (u - ((r:ℤ)+1) - ((j:ℤ)+(j:ℤ)-1)*2^e + j) := by
    linear_combination ue
  omega

theorem odd_depth {k b d r h : ℕ} (index : k=2*h+3)
    (all : Forces (Slice k b 0) d r) : b ≤ d*(k-1)+k.log2+h := by
  obtain ⟨fin,prev⟩ := two_constraints (by omega) (forced all)
  by_contra! bad
  let a := d*(k-1)
  have scale : ((k:ℤ)-1) = 2*((h:ℤ)+1) := by omega
  have eq : 2*((r:ℤ)+1)+(k-1:ℤ)*(2^d-1) =
      2*((r:ℤ)-h+((h:ℤ)+1)*2^d) := by rw [scale];ring
  rw [eq,pow_succ',mul_left_comm,mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)] at prev
  have extra : (2:ℤ)^b ∣ 2^a*(((h:ℤ)+1)*2^d) := by
    rw [mul_left_comm,←pow_add,show a+d=d*k by
      unfold a
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤k)]]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ fin) _
  rw [mul_add _ ((r:ℤ)-h),dvd_add_left extra] at prev
  have dv := dvd_trans (pow_dvd_pow (2:ℤ)
    (show a+(k.log2+(h+1)) ≤ b by unfold a;omega)) prev
  change (2:ℤ)^(a+(k.log2+(h+1))) ∣ 2^a*(r-h:ℤ) at dv
  rw [pow_add,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^a ≠ 0)] at dv
  have same : h ≡ r [MOD 2^(k.log2+(h+1))] := by
    rw [Nat.modEq_iff_dvd];exact_mod_cast dv
  obtain ⟨lo,hi⟩ := Window.Binary.top k (by omega)
  have eqn := congrFun ((Lift.trace_iff _ _ h _ _ lo hi).mpr same) 0
  rw [Lift.Trace,Lift.Trace,add_zero,add_zero,saturated h k (by omega)] at eqn
  have z := forced all 0
  rw [mul_zero,add_zero] at z
  have none := Nat.mod_eq_zero_of_dvd (dvd_trans
    (Nat.pow_dvd_pow 2 (by omega : h+1≤b)) z)
  have p := Nat.two_pow_pos h
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : h<h+1)),none] at eqn
  omega

def penalty (k : ℕ) := if Even k then 0 else k.log2+(k-3)/2

theorem ending_bound {k b d r : ℕ} (hk : 2≤k) (pb : 0<b)
    (h : Forces (Slice k b 0) d r) :
    b ≤ d*(k-1)+penalty k := by
  rw [penalty]
  split
  · rename_i e
    have := even_depth hk e pb h
    omega
  · rename_i o
    rw [Nat.even_iff] at o
    have base := odd_depth (h:=(k-3)/2) (by omega) h
    omega

end Window.Difference
