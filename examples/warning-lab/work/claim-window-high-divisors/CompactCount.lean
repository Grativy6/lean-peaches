import ExitWitness
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

-- Track k! times the current coefficient and partial sum modulo a chosen m.
def compact (n m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1%m,1%m)
  | i+1 =>
    let (c,s) := compact n m i
    let a := (n-i)*c%m
    (a,((i+1)*s+a)%m)

theorem choose_eq (n k : ℕ) : K.choose n k=n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [K.choose]
  | succ n ih => cases k <;> simp [K.choose,Nat.choose_succ_succ,ih]

theorem compact_spec (n m k : ℕ) :
    compact n m k=(n.descFactorial k%m,k.factorial*ways n k%m) := by
  induction k with
  | zero => simp [compact,zero_limit]
  | succ k ih =>
    simp only [compact,ih,Nat.mul_mod_mod,Nat.add_mod_mod,Nat.descFactorial_succ]
    rw [increment,choose_eq,mul_add,←show (k+1).factorial*n.choose (k+1)=
      (n-k)*n.descFactorial k by rw [←Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_succ],Nat.factorial_succ,
        ←Nat.mod_add_mod ((k+1)*(k.factorial*ways n k%m)),Nat.mul_mod_mod,Nat.mod_add_mod,
        ←mul_assoc]

def clears (n k p : ℕ) := (compact n (k.factorial*p) k).2=0
instance (n k p : ℕ) : Decidable (clears n k p) := by unfold clears;infer_instance

theorem clears_iff (n k p : ℕ) : clears n k p ↔ p∣ways n k := by
  rw [clears,compact_spec]
  change k.factorial*ways n k%(k.factorial*p)=0 ↔ _
  rw [←Nat.dvd_iff_mod_eq_zero,Nat.mul_dvd_mul_iff_left (Nat.factorial_pos k)]

def Receipt (u r i x : ℕ) :=
    i+1≤threshold u r ∧ ClassOne u r x ∧
    clears (row u x) (allowance u r) (2^(2^u-1+(i+1))) ∧
    x<2^(start u r+(i+1)) ∧
    Nat.lcmUpto (allowance u r) < 2^u*x ∧
    2^u*(x%2^(start u r+i))≤Nat.lcmUpto (allowance u r)

instance (u r i x : ℕ) : Decidable (Receipt u r i x) := by
  unfold Receipt ClassOne;infer_instance

theorem receipt_iff (u r i x : ℕ) : Receipt u r i x ↔ StopProof u r i x := by
  rw [Receipt,StopProof,reads_iff,ready,clears_iff]

end Window.High
