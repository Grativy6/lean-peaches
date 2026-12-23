import Twice
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

variable {n k P B b A w : ℕ}

theorem actual (h : Later k n b) (cut : k≤P) (wide : 0<B) (D : ℕ)
    (small : 128^3*n≤k^3) (box : n<(A*k)^2) (high : P*B≤2^w) :
    n.choose k ≤ n^(k/128)*(2^(2*P))^2 * (n^(A^2)*(2^w)^(middleBand n k P B).card) *
       ((2^triangle D)^2*n^(bill n k b (P*B) D)) := by
  have big := h.large
  have fit := h.past
  have span := Nat.le_mul_of_pos_right P wide
  have pos : 0<n := by omega
  let s := (n.choose k).primeFactors
  let pay (p : ℕ) := p^(n.choose k).factorization p
  let a := s.filter (fun p => P*B<p)
  have top : (∏ p∈s with p≤P*B,pay p) ≤ n^(k/128)*(2^(2*P))^2 *
      (n^(A^2)*(2^w)^(middleBand n k P B).card) := by
    let r := s.filter fun p => p≤P*B
    have low : (∏ p∈r with p≤P,pay p) ≤ n^(k/128)*(2^(2*P))^2 :=
      small_factors pos small fun _ hp => ⟨Nat.prime_of_mem_primeFactors
        (mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
    have mid : (∏ p∈r with ¬ p≤P,pay p) ≤ (n^(A^2)*(2^w)^(middleBand n k P B).card) := by
      have eq : (r.filter fun p => ¬ p≤P)=middleBand n k P B := by
        ext p
        simp only [r,s,middleBand,mem_filter,not_le,and_assoc];tauto
      rw [eq]
      apply scale_middle (by omega) (by omega) _ box
      · intro p hp
        obtain ⟨a,e,g⟩ := mem_filter.mp hp
        exact ⟨Nat.prime_of_mem_primeFactors a,cut.trans_lt e,g.trans high⟩
      have lt : n<128^3*n := by omega
      exact lt.trans_le small
    have together := Nat.mul_le_mul low mid
    rw [prod_filter_mul_prod_filter_not r] at together
    exact together
  have fst : (∏ p∈a with cycleAt p≤D,pay p) ≤ (2^triangle D)^2 := by
    let short := a.filter fun p => cycleAt p≤D
    have charged : (∏ p∈short,p) ≤ 2^triangle D := by
      apply short_charge
      intro p hp
      obtain ⟨t,le⟩ := mem_filter.mp hp
      obtain ⟨v,gt⟩ := mem_filter.mp t
      exact ⟨Nat.prime_of_mem_primeFactors v,by omega,le⟩
    apply le_trans _ (Nat.pow_le_pow_left charged _)
    rw [←prod_pow]
    apply prod_le_prod
    intro p hp
    obtain ⟨v,gt⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors v).pos
      (above_cube small (by omega))
  have snd : (∏ p∈a with ¬cycleAt p≤D,pay p) ≤ n^(bill n k b (P*B) D) := by
    have eq : (a.filter (fun p => ¬cycleAt p≤D))=late n k (P*B) D := by
      ext p
      simp only [a,s,late,mem_filter,not_le,and_assoc]
    rw [eq]
    exact (prod_le_pow_card _ _ _ (fun p _ =>
      Nat.pow_factorization_choose_le (p:=p) (k:=k) pos)).trans
        (Nat.pow_le_pow_right pos (charge h (cut.trans span) D))
  have all := Nat.mul_le_mul top (Nat.mul_le_mul fst snd)
  have compl : a=s.filter fun p => ¬p≤P*B := by ext; simp [a]
  rw [prod_filter_mul_prod_filter_not a,compl,prod_filter_mul_prod_filter_not] at all
  exact (Nat.prod_primeFactors_pow_factorization (Nat.choose_pos (by omega : k≤n)).ne').trans_le all

theorem absolute_cap (h : Later k n b) (cut : k≤P) (wide : 0<B) (D : ℕ)
    (small : 128^3*n≤k^3) (box : n<(A*k)^2) (high : P*B≤2^w) {L : ℕ} (bits : n<2^L) :
    n.choose k ≤ 2^(L*(k/128)+(2*P)*2+(L*(A^2)+w*(middleBand n k P B).card)+
      (triangle D*2+L*bill n k b (P*B) D)) := by
  apply le_trans (actual h cut wide D small box high)
  simp only [pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left bits.le _) le_rfl)
    (Nat.mul_le_mul (Nat.pow_le_pow_left bits.le _) le_rfl))
    (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left bits.le _))

end Window.BlockPrice
