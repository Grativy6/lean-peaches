import Capacity

/-! A coefficient changes at p. Its weighted contribution is zero
at the event itself, positive immediately after it. -/
noncomputable section
namespace Quiet24
open New Real Finset
variable {q p : ℕ} [NeZero q]

def ramp (P : Parameters) (q : ℕ) (x : ℝ) :=
  lambdaKSum P.d q 0 x - lambdaKSum P.d q 1 x

theorem expansion (P : Parameters) {n : ℕ} {x : ℝ} (lo : 0 < x) (hi : x ≤ (n:ℝ)) :
    ramp P q x = ∑ i ∈ Icc 1 n, lambdaKResidueClass P.d q i * (1/(i:ℝ)-1/x)⁺ := by
  have cut : ⌊x⌋₊ ≤ n := Nat.floor_le_of_le hi
  have e := primeRemainder_eq_sum_posPart (d:=P.d) (q:=q) lo cut
  unfold primeRemainder at e
  unfold ramp
  linarith only [e]

/-- This is the finite smoothed sum. Adding the d-dependent derivative
constant of the centered remainder would change the question. -/
theorem difference {R P : Parameters} (hp : p.Prime)
    (same : ∀ n < p, lambdaKResidueClass R.d q n = lambdaKResidueClass P.d q n)
    {x : ℝ} (lo : 0 < x) (hi : x ≤ (p:ℝ)+1) :
    ramp R q x - ramp P q x =
      (lambdaKResidueClass R.d q p - lambdaKResidueClass P.d q p) * (1/(p:ℝ)-1/x)⁺ := by
  have bound : x ≤ ((p+1:ℕ):ℝ) := by exact_mod_cast hi
  rw [expansion R lo bound,expansion P lo bound,←sum_sub_distrib,
    sum_eq_single_of_mem p (mem_Icc.mpr ⟨hp.pos,Nat.le_succ _⟩),sub_mul]
  intro n hn ne
  by_cases h : n < p
  · rw [same n h,sub_self]
  have big : x ≤ n := bound.trans (Nat.cast_le.mpr (by omega))
  rw [posPart_eq_zero.mpr (sub_nonpos.mpr (one_div_le_one_div_of_le lo big))]
  ring

theorem fork (P : Parameters) (hq : P.q₀ = q)
    (hp : p.Prime) (cls : p ≡ 1 [MOD q]) (high : p < P.d) :
    ∃ R S : Parameters, R.q₀ = q ∧ S.q₀ = q ∧ P.d < R.d ∧ P.d < S.d ∧
      (∀ n < p, lambdaKResidueClass R.d q n = lambdaKResidueClass S.d q n) ∧
      lambdaKResidueClass R.d q p = 2*log p ∧ lambdaKResidueClass S.d q p = 0 ∧
      (∀ x : ℝ, 0 < x → x ≤ p → ramp R q x = ramp S q x) ∧
      ∀ x : ℝ, (p:ℝ) < x → x ≤ (p:ℝ)+1 → ramp S q x < ramp R q x := by
  obtain ⟨R,r,hr,old,u⟩ := next P hq hp cls high true P.d
  obtain ⟨S,s,hs,new,v⟩ := next P hq hp cls high false P.d
  have prev (n : ℕ) (h : n < p) := (old n h).trans (new n h).symm
  change lambdaKResidueClass R.d q p = 2*log p at u
  change lambdaKResidueClass S.d q p = 0 at v
  refine ⟨R,S,r,s,hr,hs,prev,u,v,?_,?_⟩
  · intro x lo hi
    apply sub_eq_zero.mp
    rw [difference hp prev lo (by linarith),
      posPart_eq_zero.mpr (sub_nonpos.mpr (one_div_le_one_div_of_le lo hi)),mul_zero]
  · intro x lo hi
    have pp : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
    have step := sub_pos.mpr (one_div_lt_one_div_of_lt pp lo)
    apply sub_pos.mp
    rw [difference hp prev (pp.trans lo) hi,u,v,sub_zero,posPart_eq_self.mpr step.le]
    exact mul_pos (mul_pos two_pos (log_pos (by exact_mod_cast hp.one_lt))) step

end Quiet24
end
