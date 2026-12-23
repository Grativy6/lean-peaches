import FixedWeights

/- The unique near factor in the falling product has an exact price.
   The other factors pay no more than the price of j!. -/
noncomputable section
namespace Stripes.Fixed
open Center Finset Polynomial SquareTest

variable {k l j d : ℕ} {h : ℤ} {x y : ℚ} {P : ℚ[X]}

theorem same_product {s : Finset ℕ} {f g : ℕ → ℚ}
    (step : ∀ i ∈ s, ∃ r, Exact (f i) r ∧ Exact (g i) r) :
    ∃ r, Exact (∏ i ∈ s, f i) r ∧ Exact (∏ i ∈ s, g i) r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simpa using one_cost,by simpa using one_cost⟩
  | @insert i s miss ih =>
    obtain ⟨a,r,t⟩ := step i (mem_insert_self _ _)
    obtain ⟨b,p,q⟩ := ih (fun _ hi => step _ (mem_insert_of_mem hi))
    rw [prod_insert miss,prod_insert miss]
    exact ⟨_,r.mul p,t.mul q⟩

def puncture (s : Finset ℕ) (x : ℚ) := ∏ i ∈ s, (x-i)

theorem fixed_others (lt : k < j) (size : j < 2^(d+1))
    (near : Exact (x-k) h) (deep : (d:ℤ) < h) :
    ∃ r, Exact (puncture ((range j).erase k) x) r ∧
      Exact (puncture ((range j).erase k) k) r := by
  apply same_product
  intro i mem
  obtain ⟨diff,inside⟩ := mem_erase.mp mem
  have top := mem_range.mp inside
  obtain ⟨a,low,cost⟩ := natural_difference diff.symm
  have limit := Nat.log_lt_of_lt_pow (by omega : max k i ≠ 0) (by omega : max k i < 2^(d+1))
  refine ⟨_,?_,cost⟩
  convert cost.add (near.high.of_le (by omega)) using 1
  ring

theorem factorial_split (k l : ℕ) :
    puncture ((range (k+1+l)).erase k) k =
      (k.factorial:ℚ)*((-1:ℚ)^l*l.factorial) := by
  have first : (∏ i ∈ range k, ((k:ℚ)-i))=(k.factorial:ℚ) := by
    rw [← Nat.descFactorial_self,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    apply prod_congr rfl
    intro i mem
    rw [Nat.cast_sub (mem_range.mp mem).le]
  let f (i : ℕ) := if i=k then (1:ℚ) else (k:ℚ)-i
  have restore : (∏ i ∈ range (k+1+l), f i) = puncture ((range (k+1+l)).erase k) k := by
    rw [← prod_erase_mul _ f (mem_range.mpr (by omega : k < k+1+l)),show f k=1 by simp [f],mul_one]
    apply prod_congr rfl
    intro i mem
    exact ite_eq_right (mem_erase.mp mem).1
  rw [← restore,prod_range_add,prod_range_succ,show f k=1 by simp [f],mul_one]
  have initial : (∏ i ∈ range k, f i)=(k.factorial:ℚ) := by
    rw [← first]
    apply prod_congr rfl
    intro i mem
    exact ite_eq_right (mem_range.mp mem).ne
  rw [initial]
  congr 1
  have suffix : (∏ i ∈ range l, f (k+1+i)) =
      ∏ i ∈ range l, (-1:ℚ)*((i:ℚ)+1) := by
    apply prod_congr rfl
    intro i _
    unfold f
    rw [ite_eq_right (by omega : k+1+i≠k)]
    push_cast
    ring
  rw [suffix,prod_mul_distrib,prod_const,card_range,Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
  push_cast
  rfl

theorem factorial_price (lt : k < j)
    (other : Exact (puncture ((range j).erase k) k) h) :
    h ≤ (j.factorial.factorization 2:ℤ) := by
  obtain ⟨l,eq⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j by omega)
  subst j
  rw [factorial_split] at other
  have part := other.mul ((power_exact (exact_neg one_cost) l).mul
      ((show Exact ((k+1+l:ℕ):ℚ) ((k+1+l).factorization 2) from
        ⟨by positivity,nat_cost _⟩).mul
        (show Exact ((↑((k+l).choose k)):ℚ) (((k+l).choose k).factorization 2) from
          ⟨by exact_mod_cast (Nat.choose_pos (by omega : k ≤ k+l)).ne',nat_cost _⟩)))
  have eq : (k.factorial:ℚ)*((-1:ℚ)^l*l.factorial)*
      ((-1:ℚ)^l*((↑(k+1+l:ℕ):ℚ)*((k+l).choose k:ℚ)))=((k+1+l).factorial:ℚ) := by
    have mul := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k+l))
    rw [Nat.add_sub_cancel_left] at mul
    push_cast at mul
    rw [show k+1+l=k+l+1 by omega,Nat.factorial_succ,Nat.cast_mul,← mul]
    have sign : (-1:ℚ)^l*(-1)^l=1 := by rw [← mul_pow];simp
    linear_combination sign * ((↑(k+l+1:ℕ):ℚ)*((k+l).choose k:ℚ)*k.factorial*l.factorial)
  rw [eq] at part
  have total : Exact ((↑((k+1+l).factorial)):ℚ) (((k+1+l).factorial.factorization 2):ℤ) :=
    ⟨by exact_mod_cast Nat.factorial_ne_zero _,nat_cost _⟩
  have := part.unique total
  simp only [mul_zero] at this
  omega

theorem weight_near (lt : k < j) (size : j < 2^(d+1))
    (near : Exact (P.eval y-k) h) (deep : (d:ℤ) < h) :
    ∃ t ≤ (j:ℤ)+h, Exact ((weightPoly P j).eval y) t := by
  obtain ⟨r,one,two⟩ := fixed_others lt size near deep
  have low := factorial_price lt two
  rw [eval_weight,← mul_prod_erase (range j) (fun l : ℕ => P.eval y-l) (mem_range.mpr lt)]
  exact ⟨_,by omega,(price_exact j).mul (near.mul one)⟩

end Stripes.Fixed
