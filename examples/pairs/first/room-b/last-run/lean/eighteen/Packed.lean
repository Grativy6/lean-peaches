import Lifting
noncomputable section
namespace Window.Hundred
open Window.K Window.Warning Window.Exponents Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- The (k+1) partial sums occupy consecutive base B digits, smallest index first. -/
def packed (B n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => packed B n k+B^(k+1)*(along n (k+1)).2

theorem high_digit (B n k : ℕ) : packed B n (k+1)=
    packed B n k + B^(k+1)*ways n (k+1) := by
  rw [packed,along_exact]

theorem next_digit (B n k : ℕ) :
    packed B (n+1) (k+1)=packed B n (k+1)+B*packed B n k := by
  induction k with
  | zero =>
    rw [high_digit,high_digit,packed,packed,ways,zero_limit]
    ring
  | succ k ih =>
    rw [high_digit,ih,high_digit B n (k+1),high_digit B n k,ways]
    ring

theorem fits (n k : ℕ) : ways n k≤(n+1)^k := by
  induction k with
  | zero => rw [zero_limit,pow_zero]
  | succ k ih =>
    have coeff := (Nat.choose_le_pow n (k+1)).trans
      ((pow_succ' n k).le.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_succ n) _)))
    rw [increment,Window.Center.standard_choose,pow_succ',add_mul,one_mul,add_comm]
    exact Nat.add_le_add coeff ih

variable {B : ℕ}

theorem whole (capacity : (n+1)^k < B) : packed B n k < B^(k+1) := by
  induction k with
  | zero => rw [packed,pow_one];simpa only [pow_zero] using capacity
  | succ k ih =>
    have lower := ih ((Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k)).trans_lt capacity)
    have top := (fits n (k+1)).trans_lt capacity
    rw [high_digit]
    calc
      _ < B^(k+1) + B^(k+1)*ways n (k+1) := Nat.add_lt_add_right lower _
      _ = B^(k+1)*(ways n (k+1)+1) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ top).trans_eq (pow_succ _ _).symm

def advance (B D s : ℕ) := s + B*(s%D)

theorem one_step (room : (n+1)^k < B) :
    advance B (B^(k+1)) (packed B n (k+1))=packed B (n+1) (k+1) := by
  rw [advance,next_digit]
  have cut := Nat.mod_eq_of_lt (whole room)
  rw [high_digit,Nat.add_mul_mod_self_left,cut]

theorem top (room : (n+1)^k < B) :
    packed B n (k+1) / B^(k+1)=ways n (k+1) := by
  have p : 0<B := Nat.lt_of_le_of_lt (Nat.zero_le _) room
  rw [high_digit,Nat.add_mul_div_left _ _ (pow_pos p _), Nat.div_eq_of_lt (whole room),zero_add]

end Window.Hundred
