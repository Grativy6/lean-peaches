import Sixths
namespace Window.Scale
open Window.EvenRoot Window.Turn Window.K

-- Each skipped coefficient improves the slope of the forced-digit law.
def depth (m : ℕ) := skip m-m
def Paid (m d : ℕ) (x : ℤ) :=
  start m 0≤x ∧ (2:ℤ)^d*(7* |firstSign m|) ≤ 5*D m*x^(depth m)

theorem deep {m : ℕ} (pos : 0<m) : 1≤depth m ∧ depth m+(2*m-skip m)=m := by
  obtain ⟨a,b,_⟩ := skip_spec pos
  unfold depth
  omega

theorem less {m d s : ℕ} {x : ℤ} (paid : Paid m d x) (h : s≤d) :
    Paid m s x :=
  ⟨paid.1,le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) h) (by positivity)) paid.2⟩

theorem accurate {m d : ℕ} {x : ℤ} (pos : 0<m) (paid : Paid m d x) :
    (2:ℤ)^d* |R m x| ≤ H m x := by
  obtain ⟨a,_,_,c⟩ := dominates pos paid.1
  have xp : 0<x := by omega
  obtain ⟨_,mass_ok,_⟩ := ready pos c
  have hp := (pow_pos xp m).trans_le (main_term pos a mass_ok)
  have e := (bands pos paid.1).1.1
  rw [abs_of_pos hp] at e
  have rem := (bands pos paid.1).2.2
  apply le_of_mul_le_mul_left _ (by decide : (0:ℤ)<6)
  calc
    _ = 2^d*(6* |R m x|) := by ring
    _ ≤ 2^d*(7*(|firstSign m| * x^(2*m-skip m))) :=
      mul_le_mul_of_nonneg_left rem (by positivity)
    _ = (2^d*(7* |firstSign m|))*x^(2*m-skip m) := by ring
    _ ≤ (5*D m*x^depth m)*x^(2*m-skip m) :=
      mul_le_mul_of_nonneg_right paid.2 (by positivity)
    _ = 5*(D m*x^m) := by rw [mul_assoc,←pow_add,(deep pos).2,mul_assoc]
    _ ≤ 6*H m x := e

theorem closer {m n b d : ℕ} (pos : 0<m) (h : ways n (2*m)=2^b)
    (large : Paid m d (shift (2*m) n)) :
    (word m b d:ℤ)+(signBit m).toNat=(2:ℤ)^d*H m (shift (2*m) n) := by
  let x := shift (2*m) n
  let Y := (2:ℤ)^d*H m x
  obtain ⟨xp,paid,sl,_⟩ := ready pos (dominates pos large.1).2.2.2
  have p : 0 < H m x := lt_of_lt_of_le (pow_pos (by omega) m) (main_term pos xp paid)
  have yp : 0<Y := mul_pos (by positivity) p
  have cheap : |(target m b d:ℤ)-Y^2| ≤ Y := by
    unfold Y x
    rw [amount _ h,abs_mul,abs_of_nonneg (sq_nonneg _),sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (accurate pos large) (by positivity)
  have side : (target m b d:ℤ) < Y^2 ↔ firstSign m<0 := by
    rw [←sub_neg]
    unfold Y x
    rw [amount _ h,←mul_zero (((2:ℤ)^d)^2),mul_lt_mul_iff_right₀ (by positivity)]
    exact (sign pos xp sl).2
  have f := neighbor yp cheap
  rw [if_congr side rfl rfl] at f
  by_cases s : firstSign m<0 <;> simpa [word,signBit,s] using f

end Window.Scale
