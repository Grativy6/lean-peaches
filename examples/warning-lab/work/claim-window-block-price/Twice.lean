import ChargeOnce
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

variable {k n A p r : ℕ} {s : Finset ℕ}

theorem carry (pk : k≤n) (pos : 0<n) (small : n<k^3)
    (hp : p.Prime) (above : k<p) (two : 2≤(n.choose k).factorization p) :
    n%(p^2)<k := by
  have lim := Nat.log_lt_of_lt_pow pos.ne' (small.trans
    (Nat.pow_lt_pow_left above (by decide)))
  rw [Nat.factorization_choose hp pk lim] at two
  have forced : p^2≤k%p^2+(n-k)%p^2 := by
    by_contra no
    let f := fun i : ℕ => p^i≤k%p^i+(n-k)%p^i
    have inc : (Ico 1 3).filter f ⊆ {1} := by
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      rw [mem_Ico] at a
      rw [mem_singleton]
      rcases (show i=1 ∨ i=2 by omega) with h|h
      · exact h
      subst i;exact (no b).elim
    have e := card_le_card inc
    rw [card_singleton] at e
    exact (by decide : ¬ (2:ℕ)≤1) (two.trans e)
  have low : k<p^2 := above.trans_le (Nat.le_self_pow (by decide) p)
  rw [Nat.mod_eq_of_lt low] at forced
  have left := Nat.mod_lt (n-k) (pow_pos hp.pos 2)
  have eq : n%p^2=(k+(n-k)%p^2)%p^2 := by rw [Nat.add_mod_mod,Nat.add_sub_of_le pk]
  rw [eq,Nat.mod_eq_sub_mod forced,Nat.mod_eq_of_lt (by omega : k+(n-k)%p^2-p^2<p^2)]
  omega

theorem separated {p q : ℕ} (x : k<p) (y : p<q)
    (a : n%(p^2)<k) (b : n%(q^2)<k) (enough : k≤n) :
    n/(p^2)≠n/(q^2) := by
  intro eq
  have u := Nat.mod_add_div n (p^2)
  have v := Nat.mod_add_div n (q^2)
  rw [eq] at u
  have pos : 0<n/(q^2) := by
    by_contra! z;rw [Nat.eq_zero_of_le_zero z,mul_zero] at v;omega
  have gt : p^2+k≤q^2 := by
    have step := Nat.pow_le_pow_left (show p+1≤q by omega) 2
    nlinarith
  have le := Nat.mul_le_mul_right (n/q^2) gt
  rw [add_mul] at le
  have pay := Nat.le_mul_of_pos_right k pos
  have excess := u.symm.trans_lt (Nat.add_lt_add_right a _)
  have lo := Nat.mul_div_le n (q^2)
  exact excess.not_ge (by rw [add_comm]; exact (Nat.add_le_add_left pay _).trans (le.trans lo))

theorem count_squares (kn : k≤n) (pos : 0<n) (pk : 0<k)
    (small : n<k^3) (box : n<(A*k)^2)
    (high : ∀ p∈s,p.Prime ∧ k<p ∧ 2≤(n.choose k).factorization p) :
    s.card≤A^2 := by
  apply le_trans _ (card_range (A^2)).le
  have short (p) (hp : p∈s) := carry kn pos small (high p hp).1 (high p hp).2.1 (high p hp).2.2
  apply card_le_card_of_injOn (fun p => n/p^2)
  · intro p hp
    have ge := (high p hp).2.1
    rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul (pow_pos (pk.trans ge) _)]
    exact box.trans_le (by rw [mul_pow];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ge.le _))
  intro p hp q hq eq
  rcases lt_trichotomy p q with l|e|g
  · exact (separated (high p hp).2.1 l (short _ hp) (short _ hq) kn eq).elim
  · exact e
  exact (separated (high q hq).2.1 g (short _ hq) (short _ hp) kn eq.symm).elim

theorem scale_middle (kn : k≤n) (pk : 0<k)
    (small : n<k^3) (box : n<(A*k)^2) (spec : ∀ p∈s,p.Prime ∧ k<p ∧ p≤2^r) :
    (∏ p∈s,p^(n.choose k).factorization p) ≤ n^(A^2)*(2^r)^s.card := by
  have pos := pk.trans_le kn
  have per (p) (hp : p∈s) : p^(n.choose k).factorization p ≤
      (if 2≤(n.choose k).factorization p then n else 1)*2^r := by
    split
    · exact (Nat.pow_factorization_choose_le pos).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    next few =>
      rw [one_mul]
      exact (Nat.pow_le_pow_right (spec _ hp).1.pos
        (show (n.choose k).factorization p≤1 by omega)).trans (by rw [pow_one];exact (spec p hp).2.2)
  have nr := prod_le_prod per
  rw [prod_mul_distrib,←prod_filter,prod_const,prod_const] at nr
  apply nr.trans
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right pos
  apply count_squares kn pos pk small box
  intro p hp
  obtain ⟨h,m⟩ := mem_filter.mp hp
  exact ⟨(spec _ h).1,(spec _ h).2.1,m⟩

end Window.BlockPrice
