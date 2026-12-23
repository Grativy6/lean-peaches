import TwinOrders

namespace Stripes.Stride

variable {N b i m r d : ℕ}

def correction (N b i : ℕ) : ℤ :=
  w (N+b) i*((i:ℤ)*(i-1).choose b)+(-1:ℤ)^b*2^i*N

theorem correction_identity (pos : 0 < N) (above : b < i) :
    correction N b i=(-(-1:ℤ)^b)*2^i*N*residual N b (i-b-1) := by
  have eq := congrArg (Nat.cast : ℕ → ℤ)
    (moving_factors above (by omega : b < N+b))
  rw [Nat.add_sub_cancel] at eq
  simp only [Nat.cast_mul] at eq
  have signed : -((-1:ℤ)^b)*(-1)^(i-b-1)=(-1)^i := by
    rw [← sign above,mul_assoc,← pow_two,← pow_mul,mul_comm (i-b-1),pow_mul]
    simp
  rw [correction,w,show (-2:ℤ)=(-1)*2 by decide,mul_pow,residual,plus,minus]
  linear_combination
    ((-1:ℤ)^i*2^i)*eq-2^i*N*((N+b).choose b:ℤ)*((N-1).choose (i-b-1):ℤ)*signed

theorem transfer_error (h : OrderTwo m (N:ℤ)) (above : b < i)
    (actual : OrderTwo d (residual N b (i-b-1))) :
    OrderTwo (m+i+d) (correction N b i) := by
  have pos : 0 < N := (Nat.two_pow_pos m).trans_le (input_ge h)
  have s : OrderTwo 0 (-((-1:ℤ)^b)) :=
    (OrderTwo.unit (fun dvd => absurd (Int.prime_two.dvd_of_dvd_pow dvd) (by decide))).neg
  rw [correction_identity pos above]
  simpa only [zero_add,add_comm i m] using ((s.mul (OrderTwo.pow i)).mul h).mul actual

theorem unmatched (h : OrderTwo m (N:ℤ)) (above : b < i) (small : i < 2^m)
    (long : 2*i.log2 < m)
    (peak : Crosses (min b (i-b-1)) (max b (i-b-1)) r) :
    OrderTwo (m+i+(m-r)) (correction N b i) := by
  have high : max b (i-b-1)<2^m := by omega
  apply transfer_error h above
  apply unequal h high peak
  by_cases zero : min b (i-b-1)=0
  · exact Or.inl zero
  have le := (Nat.le_log2 (by omega : i ≠ 0)).mpr
    ((Nat.log2_self_le zero).trans (by omega : min b (i-b-1) ≤ i))
  exact Or.inr (by omega)

theorem centred (h : OrderTwo m (N:ℤ)) (pos : 0 < b) (small : b < 2^m) :
    OrderTwo (m+(2*b+1)+2*(m-b.log2)) (correction N b (2*b+1)) := by
  apply transfer_error h (by omega)
  rw [show 2*b+1-b-1=b by omega]
  exact middle h pos small

theorem one_exact (N : ℕ) : correction N 0 1=0 := by
  simp [correction,w]

end Stripes.Stride
