import Echo

namespace Double
open Dial Fence Shell Sector Direction Sieve Race Horizon Shift Weave Echo
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

def pair : Nat → Int × Int
  | 0 => (0,1)
  | k+1 => let (x,y) := pair k; (y,x+y)
def fib (k : Nat) := (pair k).1
theorem next (k : Nat) : fib (k+2)=fib (k+1)+fib k := by
  simp only [fib,pair];omega
theorem double (k : Nat) :
    fib (2*k+1)=fib k*fib k+fib (k+1)*fib (k+1) ∧
    fib (2*k+2)=fib (k+2)*fib (k+2)-fib k*fib k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨a,b⟩ := ih
    rw [show 2*(k+1)+1=2*k+1+2 by omega,show 2*(k+1)+2=2*k+2+2 by omega]
    have c := next (2*k+1)
    have d := next (2*k+2)
    have e := next k
    have f := next (k+1)
    grind
theorem return_distance (k : Nat) :
    fib (k+2)*fib (k+2)-fib k*fib k=fib (2*k+2) := (double k).2.symm
theorem golden_pair :
    Earliest profile (fib 10 * fib 10) (fib 12 * fib 12) := petals
theorem ribbon :
    display 10000 (fib 11 * fib 11) = (3,3167) ∧
    display 10000 (fib 13 * fib 13) = (3,3167) ∧
    profile (fib 11 * fib 11) (fib 13 * fib 13) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  apply (match_iff (by decide +kernel : 0<fib 11*fib 11)).mp
  decide +kernel
end Double
