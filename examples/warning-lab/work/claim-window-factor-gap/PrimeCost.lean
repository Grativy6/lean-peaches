import Counts
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {k n b D Q L H : ℕ} {s : Finset ℕ}

theorem repeat_cost (hk : k≤n) (pos : 0<n) (small : n≤H*H) :
    n.choose k ≤ n^H * ∏ p ∈ (n.choose k).primeFactors,p := by
  let s := (n.choose k).primeFactors
  have le (p : ℕ) (hp : p∈s) :
      p^(n.choose k).factorization p ≤ (if p≤H then n else 1)*p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    split
    · exact (Nat.pow_factorization_choose_le pos).trans
        (Nat.le_mul_of_pos_right n pr.pos)
    next large =>
      have gt : n < p^2 := by
        rw [pow_two];exact small.trans_lt (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega))
      rw [one_mul]
      exact (Nat.pow_le_pow_right pr.pos (Nat.factorization_choose_le_one gt)).trans_eq
        (pow_one _)
  have count : (s.filter (fun p => p≤H)).card ≤ H := by
    have sub : s.filter (fun p => p≤H) ⊆ Icc 1 H :=
      fun p hp => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos,
        (mem_filter.mp hp).2⟩
    simpa using card_le_card sub
  have u := prod_le_prod le
  rw [prod_mul_distrib,←prod_filter,prod_const] at u
  exact (Nat.prod_primeFactors_pow_factorization (Nat.choose_pos hk).ne').trans_le
    (u.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos count)))

theorem before_cut (pr : ∀ p∈s,p.Prime) (low : ∀ p∈s,p≤Q) :
    (∏ p∈s,p) ≤ 2^(2*Q) := by
  have inc : s ⊆ (range (Q+1)).filter (fun p => p.Prime) :=
    fun p hp => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (low p hp)),pr p hp⟩
  have h : (∏ p∈s,p) ≤ primorial Q :=
    prod_le_prod_of_subset_of_one_le inc (fun _ hy _ => (mem_filter.mp hy).2.pos)
  rw [pow_mul]
  exact h.trans (primorial_le_four_pow Q)

theorem prime_cost (h : Later k n b) (cut : k≤Q) (D : ℕ) :
    (∏ p∈(n.choose k).primeFactors,p) ≤
      2^(2*Q) * (2^triangle D*n^(bill n k b Q D)) := by
  have big := h.large
  have fit := h.past
  let s := (n.choose k).primeFactors
  let a := s.filter fun p => ¬ p≤Q
  have early : (∏ p∈s with p≤Q,p) ≤ 2^(2*Q) :=
    before_cut (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (fun _ hp => (mem_filter.mp hp).2)
  have short : (∏ p∈a with cycleAt p≤D,p) ≤ 2^triangle D := by
    apply short_charge
    intro p hp
    obtain ⟨u,le⟩ := mem_filter.mp hp
    obtain ⟨v,gt⟩ := mem_filter.mp u
    exact ⟨Nat.prime_of_mem_primeFactors v,by omega,le⟩
  have rem : (∏ p∈a with ¬cycleAt p≤D,p) ≤ n^(bill n k b Q D) := by
    have same : (a.filter (fun p => ¬cycleAt p≤D))=late n k Q D := by
      ext p
      simp only [a,s,late,mem_filter,not_le,and_assoc]
    rw [same]
    apply le_trans (prod_le_pow_card _ _ n ?_) (Nat.pow_le_pow_right (by omega)
      (charge h cut D))
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    exact prime_location (by omega) pr dv
  have together := Nat.mul_le_mul early (Nat.mul_le_mul short rem)
  rw [prod_filter_mul_prod_filter_not a,show a=s.filter (fun p => ¬ p≤Q) from rfl,
      prod_filter_mul_prod_filter_not] at together
  exact together

theorem obstruction (h : Later k n b) (cut : k≤Q) (D : ℕ)
    (size : n≤H*H) (bits : n<2^L) :
    n.choose k ≤ 2^(2*Q+triangle D+L*(H+bill n k b Q D)) := by
  have ht := h.past
  apply le_trans (repeat_cost (by omega : k≤n) (by omega) size)
  apply le_trans (Nat.mul_le_mul_left _ (prime_cost h cut D))
  rw [pow_add,pow_add,pow_mul _ L]
  calc
    _ = 2^(2*Q)*2^triangle D*n^(H+bill n k b Q D) := by rw [pow_add n];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bits.le _)

end Window.FactorGap
