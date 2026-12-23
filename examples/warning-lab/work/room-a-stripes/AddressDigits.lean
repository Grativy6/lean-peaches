import SeedFloor
import ZeroPlaces

noncomputable section
namespace Stripes.Address
open Density Window.Cover

variable {a b j r : ℕ}

theorem next_vf (n : ℕ) : vf (n+1)=(n+1).factorization 2 + vf n := by
  rw [vf,Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
    Finsupp.add_apply,vf]

theorem halve (n : ℕ) : vf n=vf (n/2)+n/2 := by
  have even (m : ℕ) : vf (2*m)=vf m+m := Nat.factorization_factorial_mul Nat.prime_two
  have odd (m : ℕ) : vf (2*m+1)=vf m+m := by
    rw [next_vf,Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*m+1),zero_add,even]
  rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with h|h
  · exact (congrArg vf h).trans (even _)
  · exact (congrArg vf h).trans (odd _)

theorem vf_small (pos : 0 < a) : vf a < a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases short : a=1
    · subst a;decide +kernel
    have := ih (a/2) (by omega) (by omega)
    rw [halve a]
    omega

theorem shift_vf (lo : a < 2^r) : vf (2^r+a)+1=2^r+vf a := by
  induction r generalizing a with
  | zero =>
    rw [pow_zero] at lo
    rw [show a=0 by omega]
    decide +kernel
  | succ n ih =>
    rw [pow_succ] at lo ⊢
    have inside := ih (a:=a/2) (by omega)
    rw [halve (2^n*2+a),halve a,show (2^n*2+a)/2=2^n+a/2 by omega]
    omega

/-- The same zero count as in the ordinary-row cover, with its
    width specified explicitly. -/
theorem vf_digits (lo : a < 2^r) : vf a + r = a + zeros r a := by
  induction r generalizing a with
  | zero =>
    rw [pow_zero] at lo
    rw [show a=0 by omega]
    decide +kernel
  | succ n ih =>
    rw [pow_succ] at lo
    rw [zeros]
    split
    · rename_i small
      have := ih small
      omega
    · have h : a-2^n < 2^n := by omega
      have shift := shift_vf h
      rw [Nat.add_sub_of_le (by omega : 2^n ≤ a)] at shift
      have := ih h
      omega

theorem has_zero (lo : a+1 < 2^r) : 1 ≤ zeros r a := by
  induction r generalizing a with
  | zero => simp at lo
  | succ n ih =>
    rw [pow_succ] at lo
    rw [zeros]
    split
    · omega
    · exact ih (by omega)

theorem low_factorial (le : a+1 < 2^(r+1)) : a ≤ vf a + r := by
  have := vf_digits (show a < 2^(r+1) by omega)
  have := has_zero le
  omega

def bits (a : ℕ) := Nat.log 2 a
def zeroBits (a : ℕ) := zeros (bits a+1) a
def floorCost (a : ℕ) := a-1-bits a

theorem below (a : ℕ) : a < 2^(bits a+1) := Nat.lt_pow_succ_log_self (by decide) _

theorem cost_digits (pos : 0 < a) : vf a=floorCost a + zeroBits a := by
  have b := vf_digits (below a)
  have fit : bits a < a := Nat.log_lt_self 2 pos.ne'
  unfold floorCost zeroBits
  omega

theorem cost_le (lt : j < a) : floorCost a ≤ j + vf (a-j-1) := by
  have h := below a
  have := low_factorial (a:=a-j-1) (r:=bits a) (by omega)
  unfold floorCost
  omega

end Stripes.Address
