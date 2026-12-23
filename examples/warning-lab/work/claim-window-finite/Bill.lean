import Auxiliary
noncomputable section
namespace Window.FiniteHits
open Polynomial

theorem value_size {A B : ℤ[X]} {d D : ℕ}
    (p : Box A d (2^D)) (q : Box B d (2^D)) (x y r : ℕ) (pos : 0<x) :
    ((hasseDeriv r (A+C (y:ℤ)*B)).eval (x:ℤ)).natAbs ≤
        2^(d*(x.log2+3)+D+(y.log2+1)) := by
  have z := ((p.add (q.scale (y:ℤ))).hasse r).at_integer x pos
  rw [Int.natAbs_natCast,←one_add_mul] at z
  have hi : 1+y ≤ 2^(y.log2+1) := by rw [Nat.add_comm];exact Nat.lt_log2_self
  calc
    _ ≤ _ := z
    _ ≤ 2^d * (2^d * (2^(y.log2+1)*2^D)*(2^(x.log2+1))^d) := by
      gcongr
      exact Nat.lt_log2_self.le
    _ = _ := by
      rw [←pow_mul]
      simp only [←pow_add]
      congr 1
      ring

theorem scale_room {k t : ℕ} (hk : 3≤k) (pt : 0<t) :
    (16*k+1)*t < k*(32*t) ∧ 2*((16*k+1)*t) < k*(32*t-1)+(2*t+k+1) := by
  have a := Nat.mul_le_mul_right t hk
  constructor
  · nlinarith
  · have e : k*(32*t-1)+k = k*(32*t) := by
      rw [←Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    nlinarith

-- The leading gap is (13k-34)tu. One unit of tu suffices for the fixed overhead.
theorem strict_bill {k u v t C H a : ℕ} (hk : 3≤k) (pt : 0<t)
    (up : v+1 ≤ 33*t*u) (big : 29*C+3*(16*k+1)+H+1 ≤ u)
    (paid : a+C=k*u) :
    (16*k+1)*t*(u+3)+H*t+(v+1) < 29*t*a := by
  have coeff : 16*k+35 ≤ 29*k := by omega
  have e := Nat.mul_le_mul_right (t*u) coeff
  have f := Nat.mul_le_mul_right t big
  have g := congrArg (29*t*·) paid
  nlinarith only [e,f,g,up,pt]

theorem absolute_floor {b : ℕ} {x : ℤ} (nz : x ≠ 0) (dv : (2:ℤ)^b ∣ x) :
    2^b ≤ x.natAbs := by
  have v := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_pow] at v
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr nz) v

end Window.FiniteHits
