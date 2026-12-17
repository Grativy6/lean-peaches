import Quiet

/-! The past can contain real prime events. Prescribe a fresh coefficient
at any subsequent class prime while keeping every earlier coefficient. -/
namespace Quiet24
open New Finset Real ArithmeticFunction
noncomputable section

variable {q p : ℕ} [NeZero q]

def amount (p : ℕ) (b : Bool) : ℝ := if b then 2 * Real.log p else 0

theorem both [Fact p.Prime] (odd : p ≠ 2) (b : Bool) :
    ∃ u : ℕ, u.Coprime p ∧ quadraticChar (ZMod p) u = if b then -1 else 1 := by
  cases b
  · exact ⟨1,Nat.coprime_one_left _,by simp⟩
  obtain ⟨u,neg⟩ := quadraticChar_exists_neg_one' (F:=ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact odd)
  refine ⟨(u : ZMod p).val,(ZMod.isUnit_iff_coprime _ _).mp ?_,?_⟩
  · rw [ZMod.natCast_zmod_val]; exact u.isUnit
  · rw [ZMod.natCast_zmod_val]; exact neg

/-- After the old prime has been fixed beyond p, the new prime can
be chosen arbitrarily large and on either side of this sign test. -/
theorem next (P : Parameters) (hq : P.q₀ = q)
    (hp : p.Prime) (cls : p ≡ 1 [MOD q]) (far : p < P.d) (b : Bool) (X : ℕ) :
    ∃ R : Parameters, R.q₀ = q ∧ X < R.d ∧
      (∀ n < p, lambdaKResidueClass R.d q n = lambdaKResidueClass P.d q n) ∧
      lambdaKResidueClass R.d q p = amount p b := by
  have hq0 := NeZero.pos q
  have mul : 18480 ∣ q := hq ▸ P.dvd_q₀
  have four : 4 ∣ q := (show 4 ∣ 18480 by decide).trans mul
  have e : 2 ∣ q := (show 2 ∣ 4 by decide).trans four
  have p4 : p % 4 = 1 := cls.of_dvd four
  have pl := hp.one_lt
  have qle := Nat.le_of_dvd (show 0 < p-1 by omega) ((Nat.modEq_iff_dvd' pl.le).mp cls.symm)
  let M := (p-1).factorial
  have pm : p.Coprime M := hp.coprime_iff_not_dvd.mpr
    (fun h ↦ by have := hp.dvd_factorial.mp h; omega)
  have dm : P.d.Coprime M := P.d_prime.coprime_iff_not_dvd.mpr
    (fun h ↦ by have := P.d_prime.dvd_factorial.mp h; omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,unit,sgn⟩ := both (p:=p) (by omega) b
  obtain ⟨t,hm,ht⟩ := Nat.chineseRemainder pm.symm P.d u
  have cop : t.Coprime (M*p) := Nat.Coprime.mul_right (hm.gcd_eq.trans dm) (ht.gcd_eq.trans unit)
  have pos : 0 < M*p := Nat.mul_pos (Nat.factorial_pos _) hp.pos
  obtain ⟨d,hd,prime,c⟩ := Nat.forall_exists_prime_gt_and_modEq (max X p) pos.ne' cop
  have prev := (c.of_dvd (dvd_mul_right M p)).trans hm
  have aq (l : ℕ) := (Nat.modEq_div_two_sub_one_iff (d:=l) (even_iff_two_dvd.mpr e) hq0.ne')
  have old : q ∣ 2*(P.d+1) ∧ ¬ q ∣ P.d+1 := hq ▸ P.q₀_dvd_and_not_dvd
  have same := (prev.of_dvd (Nat.dvd_factorial hq0 qle)).trans ((aq _).mpr old)
  let R : Parameters := ⟨q,d,mul,prime,(aq _).mp same⟩
  have : Fact R.d.Prime := ⟨prime⟩
  have high : 2 < R.d := lt_trans (by decide) R.sixty_four_lt_d
  have po := R.d_prime.odd_of_ne_two high.ne'
  refine ⟨R,rfl,(le_max_left ..).trans_lt hd,?_,?_⟩
  · intro n hn
    have o : 2 < P.d := lt_trans (by decide) P.sixty_four_lt_d
    rw [lambdaKResidueClass_eq_ite,lambdaKResidueClass_eq_ite (d:=P.d)]
    split
    · rename_i cl
      have a : n ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff n 1 q).mp (by simpa using cl)
      have n4 : n % 4 = 1 := a.of_dvd four
      have eq : (R.d:ℤ) ≡ P.d [ZMOD n] := Int.modEq_iff_dvd.mpr
        (prev.of_dvd (Nat.dvd_factorial (by omega : 0 < n) (by omega : n ≤ p-1))).dvd
      unfold lambdaKResidueClass
      rw [chiK_eq_legendreSym,chiK_eq_legendreSym,jacobiSym.legendreSym.to_jacobiSym,
        jacobiSym.legendreSym.to_jacobiSym,jacobiSym.quadratic_reciprocity_one_mod_four n4 po,
        jacobiSym.quadratic_reciprocity_one_mod_four n4 (P.d_prime.odd_of_ne_two o.ne'),
        jacobiSym.mod_left' eq]
    · rfl
  · have cast : (R.d:ZMod p) = u := (ZMod.natCast_eq_natCast_iff ..).mpr
      ((c.of_dvd (dvd_mul_left p M)).trans ht)
    have flip : chiK R.d p = if b then -1 else 1 := by
      rw [chiK_eq_legendreSym,jacobiSym.legendreSym.to_jacobiSym,
        jacobiSym.quadratic_reciprocity_one_mod_four p4 po,← jacobiSym.legendreSym.to_jacobiSym]
      unfold legendreSym
      rw [Int.cast_natCast,cast,sgn]
    have cl : (p:ZMod q) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff p 1 q).mpr cls
    cases b <;> simp [lambdaKResidueClass,flip,vonMangoldt.residueClass,
      cl,vonMangoldt_apply_prime hp,amount]
    ring

end
end Quiet24
