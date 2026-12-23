import StripeCongruence

namespace Stripes.Parity
open Finset

theorem delta (k N j : ℕ) :
    ((N+k).choose j:ℤ) - k.choose j =
      ∑ i ∈ range j, (N.choose (i+1):ℤ) * k.choose (j-(i+1)) := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ',Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_mul,Nat.choose_zero_right,one_mul,
    Nat.sub_zero,add_sub_cancel_right]

theorem delta_scale {e N i j : ℕ} (dv : 2^e ∣ N) (le : i ≤ j) (k : ℕ) :
    (2:ℤ)^e ∣ 2^Nat.log 2 j * (((N+k).choose i:ℤ)-k.choose i) := by
  have inc := Nat.choose_le_choose i (by omega : k ≤ N+k)
  have h : (2:ℤ)^e ∣ 2^Nat.log 2 i * (((N+k).choose i:ℤ)-k.choose i) := by
    rw [← Nat.cast_sub inc]
    exact_mod_cast choose_change k N e i dv
  exact dvd_trans h (mul_dvd_mul (pow_dvd_pow _ (Nat.log_mono_right le)) (dvd_refl _))

theorem double_delta {e N : ℕ} (dv : 2^e ∣ N) (j k : ℕ) :
    (2:ℤ)^(2*e) ∣ 2^(2*Nat.log 2 j) *
      ((((N+(N+k)).choose j:ℤ)-(N+k).choose j)-((N+k).choose j-k.choose j : ℤ)) := by
  rw [delta,delta,← sum_sub_distrib,Finset.mul_sum]
  apply dvd_sum
  intro i hi
  have le : i+1 ≤ j := mem_range.mp hi
  have h := delta_scale dv le 0
  rw [Nat.add_zero,Nat.choose_eq_zero_of_lt (Nat.succ_pos i),Nat.cast_zero,sub_zero] at h
  have y := delta_scale dv (Nat.sub_le j (i+1)) k
  rw [two_mul,two_mul,pow_add,pow_add,← mul_sub,mul_mul_mul_comm]
  exact mul_dvd_mul h y

/-- For j ≥ 2 the second difference gains almost twice the input
    precision. For j = 0, 1 the difference is identically zero. -/
theorem second_weight {e N : ℕ} (dv : 2^e ∣ N) (j k : ℕ) :
    (2:ℤ)^(2*e+j-2*Nat.log 2 j) ∣
    (w (N+(N+k)) j-w (N+k) j)-(w (N+k) j-w k j) := by
  by_cases z : j=0
  · simp [z,w]
  have log : 2*Nat.log 2 j ≤ j :=
    (Nat.mul_le_pow (by decide : 2 ≠ 1) _).trans (Nat.pow_log_le_self 2 z)
  have power : (2:ℤ)^j ∣ (-2:ℤ)^j := pow_dvd_pow_of_dvd (by simp) _
  have h := mul_dvd_mul (double_delta dv j k) power
  rw [← pow_add,mul_assoc] at h
  simp only [w,← mul_sub]
  apply (mul_dvd_mul_iff_left (by simp : (2:ℤ)^(2*Nat.log 2 j) ≠ 0)).mp
  rw [← pow_add,add_comm (2*Nat.log 2 j),Nat.sub_add_cancel (by omega),
    mul_comm ((-2:ℤ)^j)]
  exact h

/-- Any integer linear combination of the weights. Each coefficient of
    the normalized interpolation polynomial has this form. -/
def projection (s : Finset ℕ) (z : ℕ → ℤ) (k : ℕ) : ℤ := ∑ j ∈ s, z j*w k j

theorem mod_step {f : ℕ → ℤ} {b N : ℕ} {M : ℤ}
    (first : M ∣ f (N+b)-f b)
    (second : ∀ k, M ∣ (f (N+(N+k))-f (N+k))-(f (N+k)-f k))
    (k : ℕ) (rem : k%N=b) : M ∣ f k-f b := by
  have go (t : ℕ) : M ∣ f (N*t+b)-f b ∧ M ∣ f (N+(N*t+b))-f (N*t+b) := by
    induction t with
    | zero => simp only [mul_zero,zero_add,sub_self,dvd_zero,true_and];exact first
    | succ t ih =>
      rw [Nat.mul_succ,add_comm (N*t),add_assoc]
      constructor
      · simpa using dvd_add ih.2 ih.1
      · simpa using dvd_add (second (N*t+b)) ih.2
  have h := (go (k/N)).1
  rw [show N*(k/N)+b=k by rw [← rem,Nat.div_add_mod]] at h
  exact h

variable {s : Finset ℕ} {z : ℕ → ℤ} {gain : ℕ → ℕ} {M e b k : ℕ}

/-- One-sample bound, including weights that vanish at b. -/
theorem one_sample (coeff : ∀ j ∈ s, (2:ℤ)^gain j ∣ z j)
    (budget : ∀ j ∈ s, 0 < j → M + Nat.log 2 j ≤ gain j+e+j)
    (rem : k%2^e=b) :
    (2:ℤ)^M ∣ projection s z k - projection s z b := by
  have eq : 2^e*(k/2^e)+b=k := by rw [←rem,Nat.div_add_mod]
  rw [projection,projection,← sum_sub_distrib]
  apply dvd_sum
  intro j hj
  by_cases zero : j=0
  · simp [zero,w]
  have dv := weight_change b (2^e*(k/2^e)) e j (dvd_mul_right _ _)
  rw [eq] at dv
  rw [← mul_sub]
  apply dvd_trans _ (mul_dvd_mul (coeff _ hj) dv)
  rw [← pow_add]
  have := budget j hj (by omega)
  exact pow_dvd_pow _ (by omega)

/-- Two agreeing samples suffice on the full binary class at the
    stated precision. No smoothness assumption on the input values. -/
theorem two_samples (coeff : ∀ j ∈ s, (2:ℤ)^gain j ∣ z j)
    (budget : ∀ j ∈ s, 2 ≤ j → M + 2*Nat.log 2 j ≤ gain j+2*e+j)
    (first : (2:ℤ)^M ∣ projection s z (2^e+b) - projection s z b)
    (rem : k%2^e=b) :
    (2:ℤ)^M ∣ projection s z k - projection s z b := by
  apply mod_step first _ _ rem
  intro x
  unfold projection
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply dvd_sum
  intro j hj
  simp only [← mul_sub]
  by_cases small : j < 2
  · have eq : (w (2^e+(2^e+x)) j-w (2^e+x) j) - (w (2^e+x) j-w x j)=0 := by
      rcases (show j=0 ∨ j=1 by omega) with h|h
      · simp [h,w]
      · simp only [h,w,Nat.choose_one_right,Nat.cast_add];ring
    rw [eq,mul_zero]
    exact dvd_zero _
  apply dvd_trans _ (mul_dvd_mul (coeff j hj) (second_weight (dvd_refl (2^e)) j x))
  rw [← pow_add]
  have := budget j hj (by omega)
  exact pow_dvd_pow _ (by omega)

end Stripes.Parity
