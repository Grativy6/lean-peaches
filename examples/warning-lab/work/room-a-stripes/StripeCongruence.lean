import Propagation
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log

noncomputable section
namespace Stripes
open Polynomial

/-- Cancelling a small factor costs at most f binary digits. -/
theorem small_factor {e z : ℕ} (f i : ℕ) (pos : 0 < i) (bound : i < 2^(f+1))
    (dv : 2^e ∣ i*z) : 2^e ∣ 2^f*z := by
  induction f generalizing i z with
  | zero =>
    have : i=1 := by norm_num at bound; omega
    simpa [this] using dv
  | succ f ih =>
    by_cases h : 2 ∣ i
    · obtain ⟨u,rfl⟩ := h
      rw [pow_succ' _ (f+1)] at bound
      rw [mul_comm 2 u,mul_assoc] at dv
      rw [pow_succ,mul_assoc]
      exact ih u (by omega) (by omega) dv
    · exact dvd_mul_of_dvd_right
        (((Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_left dv) _

/-- Vandermonde and i C(N,i) = N C(N−1,i−1). -/
theorem choose_change (k N e j : ℕ) (dv : 2^e ∣ N) :
    2^e ∣ 2^(Nat.log 2 j) * ((N+k).choose j - k.choose j) := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
  simp only [Nat.choose_zero_right,one_mul,Nat.sub_zero,Nat.add_sub_cancel]
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  intro i hi
  rw [← mul_assoc]
  apply dvd_mul_of_dvd_left
  have le : i+1 ≤ j := Finset.mem_range.mp hi
  apply small_factor _ (i+1) (by omega) (le.trans_lt (Nat.lt_pow_succ_log_self (by decide) j))
  rw [mul_comm]
  cases N with
  | zero => simp
  | succ N =>
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left dv _

theorem weight_change (k N e j : ℕ) (dv : 2^e ∣ N) :
    (2:ℤ)^(e+j-Nat.log 2 j) ∣ w (N+k) j - w k j := by
  have le : k.choose j ≤ (N+k).choose j := Nat.choose_le_choose j (by omega)
  have a : (2:ℤ)^e ∣ 2^(Nat.log 2 j) * (((N+k).choose j:ℤ) - k.choose j) := by
    rw [← Nat.cast_sub le]
    exact_mod_cast choose_change k N e j dv
  have b : (2:ℤ)^j ∣ (-2:ℤ)^j := pow_dvd_pow_of_dvd (by simp) j
  have c := mul_dvd_mul a b
  rw [← pow_add,mul_assoc] at c
  rw [w,w,← mul_sub,mul_comm ((-2:ℤ)^j)]
  apply (mul_dvd_mul_iff_left (show (2:ℤ)^(Nat.log 2 j) ≠ 0 by simp)).mp
  rw [← pow_add,add_comm (Nat.log 2 j),Nat.sub_add_cancel (by have := Nat.log_le_self 2 j; omega)]
  exact c

/-- After extracting the content of the base product, retain q extra
    powers of two in the change at every pole with a changed weight. -/
def secure (e a d q : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => secure e a d q n &&
      decide (cost a d (n+1) + q ≤ e+(n+1)-Nat.log 2 (n+1))

theorem segment_change {k N e a d n q : ℕ} (dv : 2^e ∣ N) (safe : secure e a d q n) :
    C ((2:ℤ)^(totalCost a d n+q)) ∣
      onDisk a d (segment (N+k) n) - onDisk a d (segment k n) := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    simp only [secure,Bool.and_eq_true,decide_eq_true_eq] at safe
    have diff : onDisk a d (segment (N+k) (n+1)) - onDisk a d (segment k (n+1)) =
        onDisk a d (pole (n+1)) * (onDisk a d (segment (N+k) n) - onDisk a d (segment k n)) +
        C (w (N+k) (n+1) - w k (n+1)) * onDisk a d (base n) := by
      simp only [segment_next,disk_add,disk_mul,map_sub]
      simp only [onDisk,C_comp]
      ring
    rw [diff,totalCost]
    apply dvd_add
    · rw [add_comm (totalCost _ _ _),add_assoc,pow_add,C_mul]
      exact mul_dvd_mul (pole_dvd _ _ _) (ih safe.1)
    · rw [add_assoc,add_comm (totalCost _ _ _),pow_add,C_mul]
      exact mul_dvd_mul (map_dvd C (dvd_trans (pow_dvd_pow _ safe.2)
        (weight_change k N e (n+1) dv))) (base_dvd _ _ _)

def preserves (e a d n h : ℕ) : Bool :=
  secure e a d (h+1-totalCost a d n) n && decide (h+d ≤ totalCost a d n + n)

theorem transfer {k N e a d n h m : ℕ} (dv : 2^e ∣ N)
    (layer : Layer (onDisk a d (segment k n)) h m)
    (ok : preserves e a d n h) :
    Ready (N+k) a d n ∧ degree2 (onDisk a d (segment (N+k) n)) = m := by
  simp only [preserves,Bool.and_eq_true,decide_eq_true_eq] at ok
  have dd := segment_change (k:=k) dv ok.1
  have x := layer.add_high (dvd_trans (map_dvd C (pow_dvd_pow (2:ℤ)
    (show h+1 ≤ totalCost a d n + (h+1-totalCost a d n) by omega))) dd)
  rw [add_sub_cancel] at x
  exact ⟨ready_of_layer x ok.2,x.degree⟩

end Stripes
