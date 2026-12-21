import Increment

/- Count the odd entries in consecutive Pascal rows. The ordinary
   unrestricted minimum at a dyadic length is given by a small
   power of three. Only Pascal addition is used. -/
namespace Ladder
open Finset Increment

theorem group (f : ℕ → ℕ) (m : ℕ) :
    (∑ i∈range (2*m), f i) = ∑ i∈range m, (f (2*i)+f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_succ _ (2*m+1),sum_range_succ _ (2*m),
      ih,sum_range_succ _ m,add_assoc]

theorem odd (n : ℕ) : bill false (2*n+1)=2*bill false n := by
  rw [bill,bill,show 2*n+1+1=2*(n+1) by omega,group,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have o := (Pascal.pair n k).2
  have e := (Pascal.pair n k).1
  have h : (2*n+1).choose (2*k) % 2=n.choose k % 2 := by
    cases k with
    | zero => simp
    | succ k =>
      have l := (Pascal.pair n k).2
      rw [Nat.mul_succ] at e ⊢
      rw [Nat.choose_succ_succ,Nat.succ_eq_add_one]
      rw [show 2*k+2=2*k+1+1 by rfl] at e
      omega
  have g : (2*n+1).choose (2*k+1) % 2=n.choose k % 2 := by
    rw [Nat.choose_succ_succ,Nat.succ_eq_add_one]
    omega
  simp only [charge,h,g,Bool.false_eq_true,ite_false]
  exact (two_mul _).symm

theorem even (n : ℕ) : bill false (2*n)=bill false n := by
  rw [bill,bill,sum_range_succ _ (2*n),sum_range_succ _ n,group,Nat.choose_self,Nat.choose_self]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [charge,(Pascal.pair n k).1,(Pascal.pair n k).2,ite_true,add_zero,Bool.false_eq_true,ite_false]

theorem triangle (k : ℕ) : (∑ i∈range (2^k), bill false i)=3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ' 2 k,group,pow_succ' 3 k,← ih,mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [even,odd]
    omega

theorem accumulated (n : ℕ) :
    2*Survivors.minimum false n=1+∑ i∈range (n+1), bill false i := by
  induction n with
  | zero => decide
  | succ n ih => rw [step,ih,sum_range_succ _ (n+1),add_assoc]

theorem dyadic (k : ℕ) : 2*Survivors.minimum false (2^k)=3^k+3 := by
  have q := accumulated (2^k)
  rw [sum_range_succ,triangle] at q
  have e := (Pascal.boundary (show 0<2^k by positivity)).mpr ⟨k,rfl⟩
  have s : bill false (2^k)=2 := by
    obtain ⟨n,g⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^k≠0 by positivity)
    rw [g] at e ⊢
    exact (edges false n).mpr e
  omega

end Ladder
