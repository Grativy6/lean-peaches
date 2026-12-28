import InsidePrime
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

theorem grow_fee (k : ℕ) : fee (k+2) = Nat.lcm (k+2) (fee k) := by
  rw [fee,more,lcm_insert]
  rfl

theorem power_seat (hp : p.Prime) (pos : 0<a) (v : p^a∣fee k) :
    ∃ j∈seats k, p^a∣j := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have e : seats 0=∅ := by ext; simp [seat];omega
    have small := Nat.le_of_dvd (fee_pos 0) v
    simp [fee,e] at small
    have big := Nat.one_lt_pow pos.ne' hp.one_lt
    omega
  | one =>
    have e : seats 1={1} := by ext;rw [seat,mem_singleton];omega
    have small := Nat.le_of_dvd (fee_pos 1) v
    simp [fee,e] at small
    have big := Nat.one_lt_pow pos.ne' hp.one_lt
    omega
  | more k ih _ =>
    have t := (hp.pow_dvd_iff_le_factorization (fee_pos _).ne').mp v
    rw [grow_fee,Nat.factorization_lcm (by omega) (fee_pos k).ne',
      Finsupp.sup_apply,le_sup_iff] at t
    rw [more]
    rcases t with l|r
    · exact ⟨k+2,mem_insert_self ..,(hp.pow_dvd_iff_le_factorization (by omega)).mpr l⟩
    obtain ⟨j,hj,dj⟩ := ih ((hp.pow_dvd_iff_le_factorization (fee_pos k).ne').mpr r)
    exact ⟨j,mem_insert_of_mem hj,dj⟩

theorem first_seat (hp : p.Prime) (pos : 0<a) (v : p^a∣fee k) :
    ∃ y∈seats k, p^a∣y ∧ ¬p^(a+1)∣y ∧
      ∀ j∈seats k, j<y → ¬p^a∣j := by
  obtain ⟨z,hz,qp⟩ := power_seat hp pos v
  let s := (seats k).filter (fun j => p^a∣j)
  have hs : s.Nonempty := ⟨z,mem_filter.mpr ⟨hz,qp⟩⟩
  let y := s.min' hs
  obtain ⟨hy,div⟩ := mem_filter.mp (min'_mem s hs)
  have minimal : ∀ j∈seats k, j<y → ¬p^a∣j :=
    fun j loc lt dv => lt.not_ge (min'_le s j (mem_filter.mpr ⟨loc,dv⟩))
  refine ⟨y,hy,div,?_,minimal⟩
  intro also
  obtain ⟨t,ht⟩ := also
  have yspec := seat.mp hy
  change y=p^(a+1)*t at ht
  rw [pow_succ',mul_assoc] at ht
  have small : p^a*t<y := by
    have z : 0<p^a*t := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at ht;omega
    exact (lt_mul_of_one_lt_left z hp.one_lt).trans_eq ht.symm
  apply minimal (p^a*t) _ small (dvd_mul_right _ _)
  apply seat.mpr
  refine ⟨Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at ht;omega,by omega,?_⟩
  have even : y%2=k%2 := yspec.2.2
  rw [←even,ht,Nat.mul_mod p]
  rcases hp.eq_two_or_odd with h|h
  · subst p
    have dv := dvd_trans (show 2∣2^a from dvd_pow_self _ pos.ne') (dvd_mul_right _ t)
    simp [Nat.mod_eq_zero_of_dvd dv]
  rw [h,one_mul,Nat.mod_mod]

theorem single (hp : p.Prime) (hy : y∈seats k) (dv : p^a∣y)
    (small : ∀ j∈seats k, j<y → ¬p^a∣j) : count y k ≡ 1 [MOD p] := by
  rw [←ZMod.natCast_eq_natCast_iff,count,Nat.cast_sum,sum_eq_single_of_mem y hy]
  · rw [Nat.choose_self]
  intro j loc ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · simpa using (ZMod.natCast_eq_natCast_iff _ 0 p).mpr
      (Nat.modEq_zero_iff_dvd.mpr (erased hp dv (small j loc lt)))
  rw [Nat.choose_eq_zero_of_lt gt,Nat.cast_zero]

end Window.Inside
