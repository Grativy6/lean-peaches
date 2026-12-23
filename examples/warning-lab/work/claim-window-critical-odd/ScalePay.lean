import LaterOdd
namespace Window.Block

/-- Guaranteed savings in the row address after d doublings beyond 12. -/
def rebate : ℕ → ℕ
  | 0 => 0
  | d+1 => rebate d + (1+(d+1)/2)

theorem square_gain (d : ℕ) : rebate (2*d)=d*(d+2) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 2*(d+1)=2*d+1+1 by omega,rebate,rebate,ih,
        show (2*d+1)/2=d by omega,show (2*d+1+1)/2=d+1 by omega]
    ring

theorem central_pay (s d : ℕ) (lo : 12*2^d ≤ s) :
    2^(2+(d+1)/2)*Nat.centralBinom s≤4^s := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [mul_pow]
  have e : ((2:ℕ)^(2+(d+1)/2))^2 ≤ 3*s+1 := by
    rw [←pow_mul]
    have a := Nat.pow_le_pow_right (by decide : 0<2)
      (show (2+(d+1)/2)*2≤5+d by omega)
    rw [pow_add (2:ℕ) 5] at a
    omega
  exact (Nat.mul_le_mul_right _ e).trans (central_square_bound s)

theorem middle_price (n s : ℕ) (lo : 2*s ≤ n) (hi : n ≤ 2*s+1) :
    n.choose s ≤ 2*Nat.centralBinom s := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  rcases (by omega : n=2*s ∨ n=2*s+1) with rfl|rfl
  · omega
  rcases s with _|s
  · decide
  rw [Nat.choose_succ_succ]
  have h := Nat.choose_le_middle s (2*(s+1))
  rw [show 2*(s+1)/2=s+1 by omega] at h
  change (2*(s+1)).choose s + (2*(s+1)).choose (s+1) ≤ 2*(2*(s+1)).choose (s+1)
  omega

theorem scale_price (n s d : ℕ) (lo : 2*s ≤ n) (hi : n ≤ 2*s+1)
    (large : 12*2^d ≤ s) :
    2^(1+(d+1)/2)*Nat.lcmUpto n ≤ 4^s*Nat.lcmUpto (n-s) := by
  have h := lcm_bridge n s (by omega)
  have p := Nat.mul_pos (Nat.choose_pos (by omega : s≤n)) (Nat.lcmUpto_pos (n-s))
  have u := Nat.le_of_dvd p h
  have a := Nat.mul_le_mul_left (2^(1+(d+1)/2)) (middle_price n s lo hi)
  rw [←Nat.mul_assoc,←pow_succ,show 1+(d+1)/2+1=2+(d+1)/2 by omega] at a
  refine (Nat.mul_le_mul_left _ u).trans ?_
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (a.trans (central_pay s d large))

theorem from_twelve (k : ℕ) (lo : 12≤k) :
    512 * Nat.lcmUpto k ≤ 3 * 4^k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases small : k ≤ 22
    · interval_cases k <;> decide +kernel
    obtain ⟨s,eq⟩ := Nat.even_or_odd' k
    have h := ih (k-s) (by omega) (by omega)
    calc
      _ ≤ 512 * (4^s * Nat.lcmUpto (k-s)) :=
        Nat.mul_le_mul_left _ (half_price k s (by omega) (by omega))
      _ = 4^s * (512*Nat.lcmUpto (k-s)) := by ring
      _ ≤ 4^s*(3*4^(k-s)) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [Nat.mul_left_comm,←Nat.pow_add,Nat.add_sub_of_le (by omega : s≤k)]

theorem scale_lcm (k d : ℕ) (lo : 12*2^d≤k) :
    512 * 2^(rebate d)*Nat.lcmUpto k ≤ 3*4^k := by
  induction d generalizing k with
  | zero => simpa [rebate] using from_twelve k (by simpa using lo)
  | succ d ih =>
    rw [pow_succ] at lo
    obtain ⟨s,eq⟩ := Nat.even_or_odd' k
    have h := ih (k-s) (by omega)
    calc
      _ = 512*2^(rebate d)*(2^(1+(d+1)/2)*Nat.lcmUpto k) := by
        rw [rebate,pow_add];ring
      _ ≤ 512*2^(rebate d)*(4^s*Nat.lcmUpto (k-s)) :=
        Nat.mul_le_mul_left _ (scale_price k s d (by omega) (by omega) (by omega))
      _ = 4^s*(512*2^(rebate d)*Nat.lcmUpto (k-s)) := by ring
      _ ≤ 4^s*(3*4^(k-s)) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [Nat.mul_left_comm,←Nat.pow_add,Nat.add_sub_of_le (by omega : s≤k)]

end Window.Block
