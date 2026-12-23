import BitWindows
namespace Window.Turn
open Window.K Window.Warning

-- A strictly negative correction of size at most one scaled unit
-- forces the predecessor integer, including the equality boundary.
theorem predecessor {x F A B D N : ℤ} {z : ℕ}
    (xp : 0<x) (dp : 0<D) (ab : 0<B) (le : B≤A) (room : D*A≤x)
    (fp : 0<x*F-A) (lo : (x*F-A)^2<x^2*N) (hi : x^2*N<(x*F-B)^2)
    (left : (z:ℤ)^2≤N*D^2) (right : N*D^2<((z:ℤ)+1)^2) :
    (z:ℤ)+1=D*F := by
  have yp : 0<F := pos_of_mul_pos_right (by omega : 0<x*F) xp.le
  have low : 0≤D*F-1 := by have := mul_pos dp yp;omega
  have between : x*(D*F-1) ≤ D*(x*F-A) := by linarith only [room]
  have a : (D*F-1)^2<N*D^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg x)
    calc
      _ = (x*(D*F-1))^2 := by ring
      _ ≤ (D*(x*F-A))^2 := pow_le_pow_left₀ (mul_nonneg xp.le low) between _
      _ = D^2*(x*F-A)^2 := by ring
      _ < D^2*(x^2*N) := mul_lt_mul_of_pos_left lo (by positivity)
      _ = _ := by ring
  have b : N*D^2<(D*F)^2 := by
    have h := hi.trans (pow_lt_pow_left₀ (sub_lt_self (x*F) ab) (by omega) (by decide : 2≠0))
    rw [mul_pow] at h
    have r := lt_of_mul_lt_mul_left h (sq_nonneg x)
    rw [mul_pow,mul_comm (D^2)]
    exact mul_lt_mul_of_pos_right r (by positivity)
  have one := (pow_lt_pow_iff_left₀ low (by positivity) (by decide : 2≠0)).mp (a.trans right)
  have two' := (pow_lt_pow_iff_left₀ (by positivity) (mul_pos dp yp).le
    (by decide : 2≠0)).mp (left.trans_lt b)
  omega

theorem square_root_signal {n b t : ℕ} (hi : bigStart≤n) (e : ways n 16=2^b)
    (room : (2:ℤ)^t*1483659018241 ≤ shift 16 n) :
    (root b t:ℤ)+1=(2:ℤ)^t*value (shift 16 n) eighth := by
  let x := shift 16 n
  let z := root b t
  let N := base*2^b
  have p : 0<x := by unfold bigStart at hi;unfold x shift;omega
  have fact : poly 16 x = (N:ℤ) := by
    rw [show x=shift 16 n by rfl,at_center,e,norm]
    unfold N base
    push_cast
    rfl
  have h := from2 hi
  change Inside 16 2 1 eighth (-1483659018241) (-1483659018240) x at h
  rw [Inside,pow_one,one_mul,←sub_eq_add_neg,←sub_eq_add_neg,fact] at h
  have l : z^2 ≤ N*(2^t)^2 := by rw [sq z];exact Nat.sqrt_le _
  have u : N*(2^t)^2 < (z+1)^2 := by rw [sq (z+1)];exact Nat.lt_succ_sqrt _
  apply predecessor (B:=1483659018240) (N:=(N:ℤ)) p (by positivity) (by decide)
    (by decide) room h.1 h.2.1 h.2.2
  · exact_mod_cast l
  · exact_mod_cast u

set_option exponentiation.threshold 9000
theorem input_beyond {n : ℕ} (h : Later n) : 2^8192≤n := (sixteen_next n h.1 h.2).2.2.2.1

theorem fixed_room {n : ℕ} (h : Later n) : (2:ℤ)^64*1483659018241≤shift 16 n := by
  have b : 2^106 ≤ n :=
    (Nat.pow_le_pow_right (by decide) (by decide : 106≤8192)).trans (input_beyond h)
  unfold shift
  omega

theorem low_ones {n b : ℕ} (h : Later n) (e : ways n 16=2^b) :
    2^64 ∣ root b 64+1 := by
  have p := square_root_signal (beyond h.1 h.2).2 e (fixed_room h)
  have d : (2:ℤ)^64 ∣ (root b 64:ℤ)+1 := ⟨_,p⟩
  exact_mod_cast d

end Window.Turn
