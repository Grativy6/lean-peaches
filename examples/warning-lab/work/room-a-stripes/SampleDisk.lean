import SampleFloor

noncomputable section
namespace Stripes.Density
open Polynomial Window.Settling

/-- One less than the number of sample indices inside a nonempty disk.
    An empty disk gets zero. -/
def rank (k a d : ℕ) := (k-a)/2^d
def disk (k a d : ℕ) := onDisk a d (cleared k)
def size (k a d : ℕ) := degree2 (disk k a d)

theorem disk_spec (k a d : ℕ) : ∃ h, Layer (disk k a d) h (size k a d) :=
  degree2_spec (disk_nonzero (cleared_degree k).1.ne_zero a d)

def order (k a d : ℕ) := (disk_spec k a d).choose
def price (k a d : ℕ) := order k a d + vf (rank k a d)
def surplus (k a d : ℕ) := size k a d - rank k a d

theorem disk_layer (k a d : ℕ) : Layer (disk k a d) (order k a d) (size k a d) :=
  (disk_spec k a d).choose_spec

theorem integer_value (k : ℕ) (x : ℤ) : (k.factorial:ℤ) ∣ (cleared k).eval x := by
  let c := (k.factorial:ℤ)
  let n := (x%c).toNat
  have pos : 0 < c := by unfold c;exact_mod_cast Nat.factorial_pos k
  have eq : (n:ℤ) = x%c := Int.toNat_of_nonneg (Int.emod_nonneg x pos.ne')
  have dv : c ∣ x-(n:ℤ) := by
    rw [eq]
    exact ⟨_,sub_eq_iff_eq_add'.mpr (Int.emod_add_mul_ediv x c).symm⟩
  have val := dvd_trans dv (sub_dvd_eval_sub _ _ (cleared k))
  have small : c ∣ (cleared k).eval (n:ℤ) := by rw [cleared_at];exact dvd_mul_right _ _
  simpa using dvd_add val small

theorem sample {k a i d : ℕ} (hi : a+2^d*i ≤ k) :
    (disk k a d).eval (i:ℤ) = (k.factorial:ℤ)*2^(a+2^d*i) := by
  rw [disk,onDisk,eval_comp,eval_add,eval_mul,eval_C,eval_C,eval_X,
    show (a:ℤ)+2^d*i=((a+2^d*i:ℕ):ℤ) by push_cast; rfl,cleared_at,Window.K.saturated _ _ hi]
  push_cast
  rfl

theorem shifted_zero {k a i d : ℕ} (inside : a ≤ k) (lt : i < rank k a d) :
    (step (2^d) (disk k a d)).eval ((i+1:ℕ):ℤ) = 0 := by
  have bound := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp
    (show i+1 ≤ (k-a)/2^d from lt)
  rw [mul_comm (i+1),mul_add,mul_one] at bound
  have pos := Nat.two_pow_pos d
  rw [step,eval_sub,eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_one,
      Nat.cast_succ,add_sub_cancel_right,← Nat.cast_succ,
      sample (by rw [Nat.mul_succ];omega : a+2^d*(i+1) ≤ k),
      sample (by omega : a+2^d*i ≤ k),
      Nat.mul_succ,←add_assoc,pow_add]
  ring

theorem at_zero {k a d : ℕ} (low : a < 2^d) (inside : a ≤ k) :
    OrderTwo (vf k+a) ((step (2^d) (disk k a d)).eval 0) := by
  have init := sample (d:=d) (i:=0) (a:=a) (k:=k) (by simpa)
  rw [Nat.cast_zero,mul_zero,add_zero] at init
  have past : (k.factorial:ℤ) ∣ (disk k a d).eval (-1) := by
    rw [disk,onDisk,eval_comp]
    exact integer_value k _
  rw [step,eval_sub,eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_one,zero_sub,init,
    sub_eq_add_neg]
  apply ((factorial_order k).mul (OrderTwo.pow a)).add
  apply dvd_neg.mpr
  rw [mul_comm,add_assoc,pow_add]
  exact mul_dvd_mul (dvd_trans (factorial_order _).lower past) (pow_dvd_pow _ low)

theorem sample_floor {k a d : ℕ} (low : a < 2^d) (inside : a ≤ k) :
    rank k a d ≤ size k a d ∧ (size k a d = rank k a d → price k a d=vf k+a) := by
  have layer := step_layer (Nat.two_pow_pos d) (disk_layer k a d)
  have h := floor_of_wall layer (fun i hi => shifted_zero inside hi)
  exact ⟨h.1,fun eq => (h.2 eq).unique (at_zero low inside)⟩

theorem floor_any {k a d : ℕ} (low : a < 2^d) : rank k a d ≤ size k a d := by
  by_cases h : a ≤ k
  · exact (sample_floor low h).1
  · simp [rank,Nat.sub_eq_zero_of_le (by omega : k ≤ a)]

theorem expanded {k a d : ℕ} (low : a < 2^d) :
    size k a d = rank k a d + surplus k a d :=
  (Nat.add_sub_of_le (floor_any low)).symm

end Stripes.Density
