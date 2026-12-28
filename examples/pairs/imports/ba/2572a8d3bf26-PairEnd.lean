import OneSwap
import Mathlib.NumberTheory.Bertrand

/- The central binomial estimate uses the inequalities and product splitting
   of Mathlib/NumberTheory/Bertrand.lean (Mathlib contributors, Apache 2.0).
   If there were at most one prime above n, it would fit in the unused
   slot for 1 in the count of small primes. -/
namespace TwoMore
open PrimeWorkshop.Column Nat Finset

abbrev nxt := PrimeWorkshop.Column.next

theorem crowded {n : ℕ} (big : 512 ≤ n) : nxt (nxt n) ≤ 2*n := by
  by_contra! no
  let S := (Finset.range (2*n+1)).filter fun p => p.Prime ∧ (p≤2*n/3 ∨ n<p)
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  let small := fun p : ℕ => p ≤ Nat.sqrt (2*n) ∨ n < p
  have identity : ∏ p ∈ S, f p = n.centralBinom := by
    refine Eq.trans (Finset.prod_filter_of_ne ?_) n.prod_pow_factorization_centralBinom
    intro p _ h
    unfold f at h
    constructor
    · by_contra np
      rw [Nat.factorization_eq_zero_of_not_prime _ np,pow_zero] at h
      exact h rfl
    · by_contra! H
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
        (by omega : 2<n) H.2 (by omega),pow_zero] at h
      exact h rfl
  have subset : S.filter small ⊆ insert (nxt n) (Finset.Icc 2 (Nat.sqrt (2*n))) := by
    intro p hp
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hp
    obtain ⟨c,pr,_⟩ := Finset.mem_filter.mp a
    have hi := Finset.mem_range.mp c
    rcases b with lt|gt
    · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨pr.two_le,lt⟩)
    · have eq : p=nxt n := by
        have h : nxt n ≤ p := soon gt pr
        by_contra ne
        have k : nxt (nxt n) ≤ p := soon (lt_of_le_of_ne h (Ne.symm ne)) pr
        omega
      exact Finset.mem_insert.mpr (.inl eq)
  have cap : (S.filter small).card ≤ Nat.sqrt (2*n) := by
    apply (Finset.card_le_card subset).trans
    apply (Finset.card_insert_le ..).trans
    rw [Nat.card_Icc]
    have : 0 < Nat.sqrt (2*n) := Nat.sqrt_pos.mpr (by omega)
    omega
  have A : (∏ p ∈ S.filter small, f p) ≤ (2*n)^Nat.sqrt (2*n) := by
    apply (Finset.prod_le_prod (fun p _ => show f p ≤ 2*n from
      Nat.pow_factorization_choose_le (by omega : 0<2*n))).trans
    rw [Finset.prod_const]
    exact Nat.pow_le_pow_right (by omega) cap
  have B : (∏ p ∈ S with ¬ small p, f p) ≤ 4^(2*n/3) := by
    apply le_trans _ (primorial_le_four_pow _)
    refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h,l⟩ := Finset.mem_filter.mp hp
      have pr := (Finset.mem_filter.mp h).2.1
      refine (pow_right_mono₀ pr.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge fun k => l (.inl k)))
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hp
      obtain ⟨_,pr,c⟩ := Finset.mem_filter.mp a
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        (c.resolve_right fun h => b (.inr h))),pr⟩
    · exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  have bound := Nat.mul_le_mul A B
  rw [Finset.prod_filter_mul_prod_filter_not,identity] at bound
  have contra := Nat.mul_le_mul_left n bound
  rw [←mul_assoc] at contra
  exact (Nat.four_pow_lt_mul_centralBinom n (by omega)).not_ge
    (contra.trans (bertrand_main_inequality big))

theorem bracket {n a b : ℕ} (p : a.Prime) (q : b.Prime)
    (h : n<a) (u : a<b) (v : b≤2*n) : nxt (nxt n) ≤ 2*n := by
  have t : nxt n ≤ a := soon h p
  exact (soon (t.trans_lt u) q).trans v

theorem twice {n : ℕ} (h : 6 ≤ n) : nxt (nxt n) ≤ 2*n := by
  by_cases h7 : n < 7
  · exact bracket (b:=11) (by norm_num) (by norm_num) h7 (by decide) (by omega)
  by_cases h11 : n < 11
  · exact bracket (b:=13) (by norm_num) (by norm_num) h11 (by decide) (by omega)
  by_cases h17 : n < 17
  · exact bracket (b:=19) (by norm_num) (by norm_num) h17 (by decide) (by omega)
  by_cases h29 : n < 29
  · exact bracket (b:=31) (by norm_num) (by norm_num) h29 (by decide) (by omega)
  by_cases h47 : n < 47
  · exact bracket (b:=53) (by norm_num) (by norm_num) h47 (by decide) (by omega)
  by_cases h83 : n < 83
  · exact bracket (b:=89) (by norm_num) (by norm_num) h83 (by decide) (by omega)
  by_cases h157 : n < 157
  · exact bracket (b:=163) (by norm_num) (by norm_num) h157 (by decide) (by omega)
  by_cases h311 : n < 311
  · exact bracket (b:=313) (by norm_num) (by norm_num) h311 (by decide) (by omega)
  by_cases h617 : n < 617
  · exact bracket (b:=619) (by norm_num) (by norm_num) h617 (by decide) (by omega)
  exact crowded (by omega)

theorem pair_end {s : ℕ} (h : 6 ≤ s) :
    PrimeWorkshop.Column.limit s = nxt (nxt s)-1 := by
  have v := twice h
  have w : s < nxt s := (after s).1
  unfold PrimeWorkshop.Column.limit
  change min (nxt s+s-2) (nxt (nxt s)-1)=_
  omega

end TwoMore
