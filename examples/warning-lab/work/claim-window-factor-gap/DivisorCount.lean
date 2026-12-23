import LargeFactor
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {n p t : ℕ}

def summit (p : ℕ) :=
  if p=2 then 6 else if p=3 then 4 else if p≤7 then 2 else if p<32 then 1 else 0

def basePrimes := (range 32).filter (fun p => p.Prime)

theorem first_seven (hp : p.Prime) (e : t≤6) :
    (t+1)^5 * p^(summit p) ≤ (summit p+1)^5 * p^t := by
  by_cases small : p<32
  · have test : ∀ a : Fin 32, a.val.Prime → ∀ j : Fin 7,
        (j.val+1)^5*a.val^(summit a.val)≤(summit a.val+1)^5*a.val^j.val := by
      decide +kernel
    exact test ⟨p,small⟩ hp ⟨t,by omega⟩
  have z : summit p=0 := by
    rw [summit,ite_eq_right (by omega : p≠2),ite_eq_right (by omega : p≠3),
        ite_eq_right (by omega : ¬p≤7),ite_eq_right small]
  rw [z,pow_zero,mul_one,zero_add,one_pow,one_mul]
  apply le_trans (Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1<2) : t<2^t) 5)
  rw [←pow_mul,mul_comm,pow_mul];exact Nat.pow_le_pow_left (by omega) t

theorem downhill (ht : 6≤t) : (t+1+1)^5 ≤ 2*(t+1)^5 := by
  have h : 7*(t+1+1)≤8*(t+1) := by omega
  have a := Nat.pow_le_pow_left h 5
  rw [mul_pow,mul_pow] at a
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<7^5)
  rw [←mul_assoc]
  exact a.trans (Nat.mul_le_mul_right _ (by decide))

theorem best_factor (hp : p.Prime) (t : ℕ) :
    (t+1)^5 * p^(summit p) ≤ (summit p+1)^5 * p^t := by
  induction t with
  | zero => exact first_seven hp (by decide)
  | succ t ih =>
    by_cases ht : t<6
    · exact first_seven hp ht
    have go := (downhill (by omega : 6≤t)).trans (Nat.mul_le_mul_right _ hp.two_le)
    rw [pow_succ' p t, mul_left_comm _ p]
    exact (Nat.mul_le_mul_right _ go).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ ih)

theorem small_primes :
    (∏ p∈basePrimes,(summit p+1)^5) ≤ 29^5 * ∏ p∈basePrimes,p^summit p := by
  decide +kernel

theorem tau_fifth (n : ℕ) : n.divisors.card^5 ≤ 29^5*n := by
  by_cases z : n=0
  · simp [z]
  let s := n.primeFactors ∪ basePrimes
  have pr (p : ℕ) (hp : p∈s) : p.Prime := by
    rcases mem_union.mp hp with h|h
    · exact Nat.prime_of_mem_primeFactors h
    exact (mem_filter.mp h).2
  have a (p : ℕ) (_ : p∈s) (no : p∉n.primeFactors) : n.factorization p=0 := by
    rw [Nat.factorization_eq_zero_iff]
    rw [Nat.mem_primeFactors] at no;tauto
  have b (p : ℕ) (hp : p∈s) (no : p∉basePrimes) : summit p=0 := by
    have large : ¬p<32 := fun l => no (mem_filter.mpr ⟨mem_range.mpr l,pr _ hp⟩)
    rw [summit,ite_eq_right (by omega : p≠2),ite_eq_right (by omega : p≠3),
        ite_eq_right (by omega : ¬p≤7),ite_eq_right large]
  have denom : 0<∏ p∈s,p^summit p :=
    prod_pos fun p hp => pow_pos (pr p hp).pos _
  have val : (∏ p∈s,p^n.factorization p)=n := by
    apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization z).symm
    exact (prod_subset (subset_union_left (s₂:=basePrimes))
      (fun p hp no => by rw [a _ hp no,pow_zero])).symm
  have count : (∏ p∈s,(n.factorization p+1)^5)=n.divisors.card^5 := by
    rw [Nat.card_divisors z,←prod_pow]
    exact (prod_subset (subset_union_left (s₂:=basePrimes))
      (fun p hp no => by rw [a _ hp no,zero_add,one_pow])).symm
  have scale : (∏ p∈s,(summit p+1)^5) ≤ 29^5 * ∏ p∈s,p^summit p := by
    rw [←prod_subset (s₁:=basePrimes) (s₂:=s) (f:=fun p => (summit p+1)^5) subset_union_right
        (fun p hp no => by rw [b _ hp no,zero_add,one_pow]),
        ←prod_subset (s₁:=basePrimes) (s₂:=s) (f:=fun p => p^summit p) subset_union_right
        (fun p hp no => by rw [b _ hp no,pow_zero])]
    exact small_primes
  have result := prod_le_prod (s:=s) (fun p hp => best_factor (pr _ hp) (n.factorization p))
  rw [prod_mul_distrib,prod_mul_distrib,val,count] at result
  apply Nat.le_of_mul_le_mul_right _ denom
  exact result.trans ((Nat.mul_le_mul_right n scale).trans_eq (by ring))

end Window.FactorGap
