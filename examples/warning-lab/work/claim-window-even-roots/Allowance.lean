import TailSize
namespace Window.EvenRoot
open Window.Turn Window.K Window.Warning

def mass (m : ℕ) := budget m (coeffRoot m)
def slack (m : ℕ) := budget (2*m) (delta m)
def firstSign (m : ℕ) := delta m (skip m)
def signBit (m : ℕ) : Bool := decide (firstSign m < 0)

-- All bounds are computed from the allowance and requested precision.
def size (m d : ℕ) : ℤ := 2*mass m+2*slack m+2^d*slack m

theorem mass_positive (m : ℕ) : 0<mass m := by
  have h := enough_money (f:=coeffRoot m) (Nat.zero_le m)
  rw [top,abs_of_pos (positive_scale m)] at h
  exact (positive_scale m).trans_le h

theorem slack_positive {m : ℕ} (pos : 0<m) : 0<slack m :=
  (abs_pos.mpr (first_error pos)).trans_le
    (enough_money (f:=delta m) (skip_spec pos).2.1)

theorem ready {m d : ℕ} {x : ℤ} (pos : 0<m) (large : size m d≤x) :
    1≤x ∧ 2*mass m≤x ∧ 2*slack m≤x ∧ 2^d*slack m≤x := by
  have p := mass_positive m
  have u := slack_positive pos
  have v : (0:ℤ)<2^d*slack m := by positivity
  unfold size at large
  omega

theorem main_term {m : ℕ} {x : ℤ} (pos : 0<m) (xp : 1≤x) (paid : 2*mass m≤x) :
    x^m≤H m x := by
  have a := half_unit (f:=coeffRoot m) xp (Nat.zero_le m) (by simp) paid
  rw [top,Nat.sub_zero] at a
  have enough : (4:ℤ)≤D m := by
    simpa [D] using pow_le_pow_right₀ (by decide : (1:ℤ)≤4) pos
  have p : 0<x^m := pow_pos (by omega) _
  have := mul_le_mul_of_nonneg_right enough p.le
  have := neg_le_abs (form m (coeffRoot m) x-D m*x^m)
  unfold H
  omega

theorem sign {m : ℕ} {x : ℤ} (pos : 0<m) (xp : 1≤x) (paid : 2*slack m≤x) :
    (0<R m x ↔ 0<firstSign m) ∧ (R m x<0 ↔ firstSign m<0) :=
  signed xp (skip_spec pos).2.1 (skip_spec pos).2.2.2 (first_error pos) paid

theorem error_bound {m : ℕ} {x : ℤ} (pos : 0<m) (xp : 1≤x) :
    |R m x| ≤ slack m*x^(m-1) := by
  apply le_trans (bound (s:=2*m) (f:=delta m) (j:=m+1) xp (fun i l => vanishes (by omega)))
  rw [show 2*m-(m+1)=m-1 by omega]
  exact le_rfl

theorem precision_paid {m d : ℕ} {x : ℤ} (pos : 0<m) (large : size m d≤x) :
    (2:ℤ)^d * |R m x| ≤ H m x := by
  obtain ⟨xp,h,_,b⟩ := ready pos large
  calc
    _ ≤ 2^d*(slack m*x^(m-1)) :=
      mul_le_mul_of_nonneg_left (error_bound pos xp) (by positivity)
    _ = 2^d*slack m*x^(m-1) := by ring
    _ ≤ x*x^(m-1) := mul_le_mul_of_nonneg_right b (pow_nonneg (by omega) _)
    _ = x^m := by rw [←pow_succ',Nat.sub_add_cancel pos]
    _ ≤ H m x := main_term pos xp h

theorem ready_at {m d n : ℕ}
    (h : size m d + 2*m ≤ (n:ℤ)) : size m d ≤ shift (2*m) n := by
  unfold shift
  push_cast
  omega

end Window.EvenRoot
