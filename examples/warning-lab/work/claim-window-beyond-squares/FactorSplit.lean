import MiddleBand
import Counts
import PrimeCost
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

variable {k n P B b A Q H L : ℕ}

theorem few_repetitions (kn : k≤n) (pn : 0<n) (small : 128^3*n≤k^3) :
    n.choose k ≤ n^(k/128) * (∏ p∈(n.choose k).primeFactors,p)^2 := by
  let s := (n.choose k).primeFactors
  have le (p : ℕ) (hp : p∈s) :
      p^(n.choose k).factorization p ≤ (if p≤k/128 then n else 1)*p^2 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    split
    · exact (Nat.pow_factorization_choose_le pn).trans
        (Nat.le_mul_of_pos_right n (pow_pos pr.pos _))
    next large =>
      have gt : n < p^3 := by
        have h := small.trans_lt (Nat.pow_lt_pow_left (by omega : k<128*p)
          (by decide : 3≠0))
        rw [mul_pow] at h;exact Nat.lt_of_mul_lt_mul_left h
      have lim : (n.choose k).factorization p<3 :=
        Nat.factorization_choose_le_log.trans_lt (Nat.log_lt_of_lt_pow pn.ne' gt)
      rw [one_mul]
      exact Nat.pow_le_pow_right pr.pos (by omega)
  have count : (s.filter (fun p => p≤k/128)).card ≤ k/128 := by
    have sub : s.filter (fun p => p≤k/128) ⊆ Icc 1 (k/128) :=
      fun p hp => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos,
        (mem_filter.mp hp).2⟩
    simpa using card_le_card sub
  have u := prod_le_prod le
  rw [prod_mul_distrib,←prod_filter,prod_const,prod_pow] at u
  exact (Nat.prod_primeFactors_pow_factorization (Nat.choose_pos kn).ne').trans_le
    (u.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pn count)))

theorem two_cuts (h : Later k n b) (cut : k≤P) (wide : 0<B) (D : ℕ) :
    (∏ p∈(n.choose k).primeFactors,p) ≤
      2^(2*P)*n^(middleBand n k P B).card * (2^triangle D*n^(bill n k b (P*B) D)) := by
  have big := h.large
  have fit := h.past
  have span := Nat.le_mul_of_pos_right P wide
  let s := (n.choose k).primeFactors
  let a := s.filter fun p => P*B<p
  have bound (p : ℕ) (hp : p∈s) : p≤n := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact prime_location (by omega) pr dv
  have top : (∏ p∈s with p≤P*B,p) ≤ 2^(2*P)*n^(middleBand n k P B).card := by
    let r := s.filter fun p => p≤P*B
    have below : (∏ p∈r with p≤P,p) ≤ 2^(2*P) :=
      before_cut (fun _ hp => Nat.prime_of_mem_primeFactors
        (mem_filter.mp (mem_filter.mp hp).1).1) (fun _ hp => (mem_filter.mp hp).2)
    have mid : (∏ p∈r with ¬ p≤P,p) ≤ n^(middleBand n k P B).card := by
      have eq : (r.filter fun p => ¬ p≤P)=middleBand n k P B := by
        ext p
        simp only [r,s,middleBand,mem_filter,not_le];tauto
      rw [eq]
      exact prod_le_pow_card _ _ _ (fun p hp => bound p (mem_filter.mp hp).1)
    have together := Nat.mul_le_mul below mid
    rw [prod_filter_mul_prod_filter_not r] at together
    exact together
  have fst : (∏ p∈a with cycleAt p≤D,p) ≤ 2^triangle D := by
    apply short_charge
    intro p hp
    obtain ⟨t,le⟩ := mem_filter.mp hp
    obtain ⟨v,gt⟩ := mem_filter.mp t
    exact ⟨Nat.prime_of_mem_primeFactors v,by omega,le⟩
  have snd : (∏ p∈a with ¬cycleAt p≤D,p) ≤ n^(bill n k b (P*B) D) := by
    have eq : (a.filter (fun p => ¬cycleAt p≤D))=late n k (P*B) D := by
      ext p
      simp only [a,s,late,mem_filter,not_le,and_assoc]
    rw [eq]
    exact (prod_le_pow_card _ _ _ (fun p hp => bound p (mem_filter.mp hp).1)).trans
      (Nat.pow_le_pow_right (by omega) (charge h (cut.trans span) D))
  have all := Nat.mul_le_mul top (Nat.mul_le_mul fst snd)
  have compl : a=s.filter fun p => ¬p≤P*B := by ext; simp [a]
  rw [prod_filter_mul_prod_filter_not a,compl,prod_filter_mul_prod_filter_not] at all
  exact all

theorem split_bound (h : Later k n b) (cut : k≤P) (wide : 0<B) (D : ℕ)
    (small : 128^3*n≤k^3) (bits : n<2^L) :
    n.choose k ≤ 2^(L*(k/128)+2*(2*P+triangle D+
      L*((middleBand n k P B).card+bill n k b (P*B) D))) := by
  have lt := h.past
  have f := few_repetitions (by omega : k≤n) (by omega) small
  have u := two_cuts h cut wide D
  rw [pow_add,mul_comm 2 (2*P+triangle D+_)]
  apply f.trans
  apply Nat.mul_le_mul
  · rw [pow_mul]; exact Nat.pow_le_pow_left bits.le _
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  apply u.trans
  rw [pow_add,pow_add,pow_mul 2 L,pow_add (2^L)]
  have am := Nat.pow_le_pow_left bits.le (middleBand n k P B).card
  have ab := Nat.pow_le_pow_left bits.le (bill n k b (P*B) D)
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ am) (Nat.mul_le_mul_left _ ab)).trans
  exact le_of_eq (by ring)

end Window.Beyond
