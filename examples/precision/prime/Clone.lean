import Square

/-! Keep the box at q. Change the auxiliary prime alone. -/
namespace Twist27
open New Quiet24 Real Finset
noncomputable section
variable {q : ℕ} [NeZero q] {β H : ℝ}

theorem unchanged_sign (P R : Parameters) {n : ℕ} (four : n%4 = 1)
    (same : R.d ≡ P.d [MOD n]) : chiK R.d n = chiK P.d n := by
  have eq : (R.d:ℤ) ≡ P.d [ZMOD n] := Int.modEq_iff_dvd.mpr same.dvd
  have high (T : Parameters) : 2 < T.d := lt_trans (by decide) T.sixty_four_lt_d
  rw [chiK_eq_legendreSym,chiK_eq_legendreSym,jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.quadratic_reciprocity_one_mod_four four (R.d_prime.odd_of_ne_two (high R).ne'),
    jacobiSym.quadratic_reciprocity_one_mod_four four (P.d_prime.odd_of_ne_two (high P).ne'),
    jacobiSym.mod_left' eq]

/-- Every earlier coefficient can be retained simultaneously by one
arbitrarily remote prime that clears every original twist in the box. -/
theorem clone (P : Parameters) (hq : P.q₀ = q)
    (above : 1/2 < β) (H : ℝ) (X : ℕ) :
    ∃ R : Parameters, R.q₀ = q ∧ X < R.d ∧ Clear q β H R ∧
      ∀ n < P.d^2, lambdaKResidueClass R.d q n = lambdaKResidueClass P.d q n := by
  classical
  let S := (range (P.d^2)).filter fun n ↦ ¬ P.d ∣ n
  let M := q * ∏ i ∈ S, i
  obtain ⟨mult,_,cop⟩ := classData P hq
  have unit : P.d.Coprime M :=
    cop.mul_right (Nat.Coprime.prod_right fun i hi ↦
      P.d_prime.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2)
  obtain ⟨R,eq,large,same,good⟩ := refine_class P hq above H (dvd_mul_right ..) unit X
  refine ⟨R,eq,large,good,?_⟩
  intro n early
  by_cases pp : IsPrimePow n
  · rw [lambdaKResidueClass_eq_ite,lambdaKResidueClass_eq_ite (d:=P.d)]
    split
    · rename_i cl
      have c : n ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using cl)
      have n4 : n%4=1 := c.of_dvd ((show 4 ∣ 18480 by decide).trans mult)
      have mem : n ∈ S :=
        mem_filter.mpr ⟨mem_range.mpr early,unramified P hq pp cl early⟩
      have inc : n ∣ M := (dvd_prod_of_mem id mem).trans (dvd_mul_left _ _)
      unfold lambdaKResidueClass
      rw [unchanged_sign P R n4 (same.of_dvd inc)]
    · rfl
  · simp [lambdaKResidueClass,ArithmeticFunction.vonMangoldt.residueClass,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr pp]

theorem same_curve (P : Parameters) (hq : P.q₀ = q)
    (above : 1/2 < β) (H : ℝ) (X : ℕ) :
    ∃ R : Parameters, R.q₀ = q ∧ X < R.d ∧ P.d < R.d ∧ Clear q β H R ∧
      (∀ x : ℝ, 0 < x → x ≤ (P.d:ℝ)^2 → ramp R q x = ramp P q x) ∧
      lambdaKResidueClass R.d q (P.d^2) = 0 ∧ lambdaKResidueClass P.d q (P.d^2) = log P.d := by
  obtain ⟨R,h,far,good,agree⟩ := clone P hq above H (max X P.d)
  have later := (le_max_right ..).trans_lt far
  refine ⟨R,h,(le_max_left ..).trans_lt far,later,good,?_,isolated P hq R later.ne'
    (by exact dvd_pow_self _ (by decide : 2 ≠ 0)),at_square P hq⟩
  intro x lo hi
  have fit : Fits P (P.d^2) R := ⟨h.trans hq.symm,later.le,by simpa only [hq] using agree⟩
  have curve := congrFun (unchanged fit) ⟨x,lo,by exact_mod_cast hi⟩
  simpa only [past,hq] using curve

end
end Twist27
