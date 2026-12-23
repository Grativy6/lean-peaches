import OddRows
import Perturb

noncomputable section
namespace Window.Block
open Finset Window.K Window.Warning

theorem run_one (N u r : ℕ) (d : 2^u ∣ N) (lt : r < 2^u) :
    One (run N 0 r) := by
  induction r with
  | zero => simp [run,One]
  | succ i ih =>
    have pos : 0 < u := by
      by_contra! h
      rw [show u=0 by omega,Nat.pow_zero] at lt
      omega
    have miss : ¬2^(u-1+1) ∣ i+1 := by
      rw [Nat.sub_add_cancel pos]
      exact fun h => (Nat.not_le.mpr lt) (Nat.le_of_dvd (by omega) h)
    have dv := small_dvd (i+1) (u-1) miss
    have e : ((i+1:ℕ):R)*2 ∣ (N:R) := by
      apply dvd_trans (mul_dvd_mul_right dv 2)
      rw [←pow_succ,Nat.sub_add_cancel pos]
      exact (cast_dvd _ _).mpr d
    have even : (2:R) ∣ part (N:R) (i+1) := by
      apply (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (by omega : i+1 ≠ 0) :
        ((i+1:ℕ):R) ≠ 0)).mp
      rwa [small_mul _ _ _ d (by omega) lt]
    rw [run,prod_range_succ,Nat.zero_add]
    apply (ih (by omega)).mul
    rw [One,sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr even

theorem run_choose (n u r : ℕ) (d : 2^u ∣ n+1) (lt : r < 2^u) :
    run (n+1) 0 r = (-1:R)^r * (K.choose n r:R) := by
  induction r with
  | zero => simp [run,K.choose]
  | succ i ih =>
    have h := congrArg (fun k : ℕ => (k:R)) (adjacent n i)
    have f := small_mul _ _ _ d (by omega : 0 < i+1) lt
    push_cast at h
    rw [run,prod_range_succ,Nat.zero_add]
    change run (n+1) 0 i * _ = _
    rw [ih (by omega),pow_succ]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : i+1 ≠ 0) : ((i+1:ℕ):R) ≠ 0)
    push_cast at f ⊢
    linear_combination (-1:R)^i * h - (-1:R)^i * (K.choose n i:R) * f

theorem even_run (n u j : ℕ) (d : 2^u ∣ n+1) (lt : 2*j < 2^u) :
    run (n+1) 0 (2*j) = (K.choose n (2*j) : R) := by
  rw [run_choose n u _ d lt,pow_mul,neg_one_sq,one_pow,one_mul]

def meter (N M : ℕ) :=
  ∑ j ∈ range M, reciprocal j * run N 0 (2*j)

theorem meter_count (n u m : ℕ) (d : 2^u ∣ n+1) (lt : 2*m < 2^u) :
    (ways n (2*m+1):R) = ((n+1:ℕ):R)*meter (n+1) (m+1) := by
  induction m with
  | zero =>
    have z : reciprocal 0 = 1 := by simpa [O] using odd_inv 0
    simp [meter,run,z,one_count]
  | succ m ih =>
    let j := m+1
    have step : (K.choose n (2*j):R)+(K.choose n (2*j+1):R) =
        ((n+1:ℕ):R)*(reciprocal j*(K.choose n (2*j):R)) := by
      have h := congrArg (fun z : ℕ => (z:R)) (adjacent n (2*j))
      push_cast at h
      have odd := odd_inv j
      unfold O at odd
      push_cast
      linear_combination reciprocal j * h -
        ((K.choose n (2*j):R)+(K.choose n (2*j+1):R))*odd
    rw [increment,show 2*(m+1) = 2*m+1+1 by omega,increment n (2*m+1)]
    change ((ways n (2*m+1) + K.choose n (2*j) + K.choose n (2*j+1):ℕ):R) = _
    rw [Nat.cast_add,Nat.cast_add,add_assoc,step,ih (by omega),←mul_add,meter,meter,
      sum_range_succ _ j,even_run n u j d lt]

theorem meter_step (N t a : ℕ) :
    meter N (2^t*(a+1)) = meter N (2^t*a) + run N 0 (2^(t+1)*a)*wave N t a := by
  unfold meter wave
  rw [Nat.mul_succ,sum_range_add,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_succ',run_split,Nat.zero_add]
  ring

end Window.Block
