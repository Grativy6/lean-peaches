import Allowance
namespace Window.EvenRoot
open Window.Turn Window.K

-- At most Y units either side of Y². A negative residual selects
-- the integer just below Y. The endpoint Y=1 is included.
theorem neighbor {N : ℕ} {Y : ℤ} (yp : 0<Y) (cheap : |(N:ℤ)-Y^2| ≤ Y) :
    (Nat.sqrt N:ℤ) + (if (N:ℤ)<Y^2 then 1 else 0) = Y := by
  obtain ⟨l,r⟩ := abs_le.mp cheap
  have zero : 0≤Y-1 := by omega
  have a : (Y-1)^2 ≤ (N:ℤ) := by linarith
  have b : (N:ℤ)<(Y+1)^2 := by linarith
  have p : (Nat.sqrt N:ℤ)^2 ≤ N := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le N
  have q : (N:ℤ)<((Nat.sqrt N:ℤ)+1)^2 := by
    rw [sq]
    exact_mod_cast Nat.lt_succ_sqrt N
  have w := (pow_lt_pow_iff_left₀ zero (by positivity) (by decide : 2≠0)).mp (a.trans_lt q)
  have v := (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2≠0)).mp
    (p.trans_lt b)
  split
  · next lt =>
      have := (pow_lt_pow_iff_left₀ (by positivity) yp.le (by decide : 2≠0)).mp (p.trans_lt lt)
      omega
  · next nlt =>
      have := (pow_lt_pow_iff_left₀ yp.le (by positivity) (by decide : 2≠0)).mp
        ((le_of_not_gt nlt).trans_lt q)
      omega

def seedBase (m : ℕ) := (4^m)^2 * (2^(2*m)*(2*m).factorial)
def target (m b d : ℕ) := seedBase m * 2^b * (2^d)^2
def word (m b d : ℕ) := Nat.sqrt (target m b d)

theorem amount {m n b : ℕ} (d : ℕ) (h : ways n (2*m)=2^b) :
    (target m b d:ℤ)-(2^d*H m (shift (2*m) n))^2 =
    (2^d)^2*R m (shift (2*m) n) := by
  rw [residual_value,at_center,h]
  unfold target seedBase D Window.Turn.norm
  push_cast
  ring

theorem floor_rule {m n b d : ℕ} (pos : 0<m) (h : ways n (2*m)=2^b)
    (large : size m d ≤ shift (2*m) n) :
    (word m b d:ℤ)+(signBit m).toNat=(2:ℤ)^d*H m (shift (2*m) n) := by
  let x := shift (2*m) n
  let Y := (2:ℤ)^d*H m x
  obtain ⟨xp,paid,sl,_⟩ := ready pos large
  have p : 0 < H m x := lt_of_lt_of_le (pow_pos (by omega) m) (main_term pos xp paid)
  have yp : 0<Y := mul_pos (by positivity) p
  have cheap : |(target m b d:ℤ)-Y^2| ≤ Y := by
    unfold Y x
    rw [amount _ h,abs_mul,abs_of_nonneg (sq_nonneg _),sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (precision_paid pos large) (by positivity)
  have side : (target m b d:ℤ) < Y^2 ↔ firstSign m<0 := by
    rw [←sub_neg]
    unfold Y x
    rw [amount _ h,←mul_zero (((2:ℤ)^d)^2),mul_lt_mul_iff_right₀ (by positivity)]
    exact (sign pos xp sl).2
  have f := neighbor yp cheap
  rw [if_congr side rfl rfl] at f
  by_cases s : firstSign m<0 <;> simpa [word,signBit,s] using f

theorem low_word {m n b d : ℕ} (pos : 0<m) (h : ways n (2*m)=2^b)
    (large : size m d ≤ shift (2*m) n) :
    2^d ∣ word m b d+(signBit m).toNat := by
  have p : (2:ℤ)^d ∣ (word m b d:ℤ)+(signBit m).toNat :=
    ⟨_,floor_rule pos h large⟩
  exact_mod_cast p

end Window.EvenRoot
