import LatePrice
noncomputable section
namespace Window.PowerGap
open Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

variable {k n b P B p : ℕ}

theorem above_cube (small : 128^3*n≤k^3) (large : k/128<p) :
    (n.choose k).factorization p ≤ 2 := by
  have gt : n < p^3 := by
    have h := small.trans_lt (Nat.pow_lt_pow_left (by omega : k<128*p)
      (by decide : 3≠0))
    rw [mul_pow] at h;exact Nat.lt_of_mul_lt_mul_left h
  by_cases z : n=0
  · subst n
    exact Nat.factorization_choose_le_log.trans (by simp)
  exact Nat.le_of_lt_succ (Nat.factorization_choose_le_log.trans_lt
    (Nat.log_lt_of_lt_pow z gt))

theorem small_factors {s : Finset ℕ} (pn : 0<n) (small : 128^3*n≤k^3)
    (pr : ∀ p∈s,p.Prime ∧ p≤P) :
    (∏ p∈s,p^(n.choose k).factorization p) ≤ n^(k/128)*(2^(2*P))^2 := by
  have le (p) (hp : p∈s) :
      p^(n.choose k).factorization p ≤ (if p≤k/128 then n else 1)*p^2 := by
    have prime := (pr p hp).1
    split
    · exact (Nat.pow_factorization_choose_le pn).trans
        (Nat.le_mul_of_pos_right n (pow_pos prime.pos _))
    next large =>
      rw [one_mul]
      exact Nat.pow_le_pow_right prime.pos (above_cube small (by omega))
  have count : (s.filter (fun p => p≤k/128)).card ≤ k/128 := by
    have sub : s.filter (fun p => p≤k/128) ⊆ Icc 1 (k/128) :=
      fun p hp => mem_Icc.mpr ⟨(pr p (mem_filter.mp hp).1).1.pos,
        (mem_filter.mp hp).2⟩
    simpa using card_le_card sub
  have u := prod_le_prod le
  rw [prod_mul_distrib,←prod_filter,prod_const,prod_pow] at u
  exact u.trans (Nat.mul_le_mul (Nat.pow_le_pow_right pn count)
    (Nat.pow_le_pow_left (before_cut (fun p h => (pr p h).1) (fun p h => (pr p h).2)) 2))

/-- Retain the multiplicities, including the prime groups near the square root. -/
theorem once_only (h : Later k n b) (cut : k≤P) (wide : 0<B) (D : ℕ)
    (small : 128^3*n≤k^3) :
    n.choose k ≤ n^(k/128)*(2^(2*P))^2 * n^(middleBand n k P B).card *
       ((2^triangle D)^2*n^(bill n k b (P*B) D)) := by
  have big := h.large
  have fit := h.past
  have span := Nat.le_mul_of_pos_right P wide
  have pos : 0<n := by omega
  let s := (n.choose k).primeFactors
  let pay (p : ℕ) := p^(n.choose k).factorization p
  let a := s.filter (fun p => P*B<p)
  have top : (∏ p∈s with p≤P*B,pay p) ≤ n^(k/128)*(2^(2*P))^2 *
      n^(middleBand n k P B).card := by
    let r := s.filter fun p => p≤P*B
    have low : (∏ p∈r with p≤P,pay p) ≤ n^(k/128)*(2^(2*P))^2 :=
      small_factors pos small fun _ hp => ⟨Nat.prime_of_mem_primeFactors
        (mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
    have mid : (∏ p∈r with ¬ p≤P,pay p) ≤ n^(middleBand n k P B).card := by
      have eq : (r.filter fun p => ¬ p≤P)=middleBand n k P B := by
        ext p
        simp only [r,s,middleBand,mem_filter,not_le,and_assoc];tauto
      rw [eq]
      exact prod_le_pow_card _ _ _ (fun _ _ => Nat.pow_factorization_choose_le pos)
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

theorem cap (h : Later k n b) (cut : k≤P) (wide : 0<B) (D : ℕ)
    (small : 128^3*n≤k^3) {L : ℕ} (bits : n<2^L) :
    n.choose k ≤ 2^(L*(k/128)+(2*P)*2+L*(middleBand n k P B).card+
      (triangle D*2+L*bill n k b (P*B) D)) := by
  apply le_trans (once_only h cut wide D small)
  simp only [pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left bits.le _) le_rfl) (Nat.pow_le_pow_left bits.le _))
    (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left bits.le _))

end Window.PowerGap
