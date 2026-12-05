import clients.MovingPair
import clients.IsolatedPrime

/-! # A prime that survives in the signed moving-pair bill

Two opposite turns use the same billing window. This file isolates a jump in
its exact cross term, before making any claim about the direction of the turn. -/

namespace CleanPeaches.PrimeTurn
open Finset
open scoped ArithmeticFunction.Moebius
open MovingPair

private theorem floor_unchanged {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (small : d < p) :
    p/d = (p-1)/d := by
  have h : ¬ d ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have succ : p-1+1 = p := Nat.sub_add_cancel hp.pos
  simpa only [succ] using (Nat.succ_div_of_not_dvd (a := p-1) (b := d) (by simpa only [succ] using h))

private theorem rem_rises {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (small : d < p) :
    p%d = (p-1)%d+1 := by
  have atp := Nat.mod_add_div p d
  have prev := Nat.mod_add_div (p-1) d
  rw [floor_unchanged hp hd small] at atp
  have pos := hp.pos
  omega

/-- At a prime above all baseline labels, only the divisor 1 contributes a floor jump. -/
theorem base_prime_step {H p : ℕ} (hH : 0 < H) (hp : p.Prime) (big : H+1 < p) :
    (base H).value p - (base H).value (p-1) = 1 := by
  have gap (d : ℕ) (hd : d ∈ Icc 1 H) :
      (μ d : ℚ)*((p/d : ℕ) : ℚ) - (μ d : ℚ)*(((p-1)/d : ℕ) : ℚ) =
        if d = 1 then 1 else 0 := by
    by_cases one : d = 1
    · subst d
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.div_one, ite_true]
      exact_mod_cast (show (p : ℤ) - ((p-1 : ℕ) : ℤ) = 1 by omega)
    · have bounds := mem_Icc.mp hd
      rw [floor_unchanged hp (by omega) (by omega), sub_self, ite_eq_right one]
  have total : (∑ d ∈ Icc 1 H, (μ d : ℚ)*((p/d : ℕ) : ℚ)) -
      (∑ d ∈ Icc 1 H, (μ d : ℚ)*(((p-1)/d : ℕ) : ℚ)) = 1 := by
    rw [← sum_sub_distrib, sum_congr rfl gap]
    simp [hH.ne']
  rw [floor_reading, floor_reading, floor_unchanged hp (by omega : 1 < H+1) big]
  linarith only [total]

variable {p : ℕ} [Fact p.Prime]

private theorem product_le_one {x y : ℚ} (hx : x ≤ 1) (hy₀ : 0 ≤ y) (hy : y ≤ 1) :
    x*y ≤ 1 := (mul_le_mul_of_nonneg_right hx hy₀).trans (by simpa only [one_mul] using hy)

private theorem slope_integral {H : ℕ} (big : H < p) : padicNorm p (FirstPower.moebiusSlope H) ≤ 1 := by
  unfold FirstPower.moebiusSlope
  apply padicNorm.sum_le' _ zero_le_one
  intro d hd
  have bounds := mem_Icc.mp hd
  have nd : ¬p ∣ d := fun z ↦ by have := Nat.le_of_dvd (by omega : 0 < d) z; omega
  rw [padicNorm.div, (padicNorm.nat_eq_one_iff d).2 nd, div_one]
  exact padicNorm.of_int _

/-- A prime above the cutoff is absent from the denominators of every reading. -/
theorem base_integral {H : ℕ} (big : H < p) (k : ℕ) : padicNorm p ((base H).value k) ≤ 1 := by
  rw [floor_reading]
  apply padicNorm.sub.trans
  apply max_le
  · apply padicNorm.sum_le' _ zero_le_one
    intro d _
    rw [padicNorm.mul]
    exact product_le_one (padicNorm.of_int _) (padicNorm.nonneg _) (padicNorm.of_nat _)
  · rw [padicNorm.mul,padicNorm.mul]
    exact product_le_one (product_le_one (padicNorm.of_nat _) (padicNorm.nonneg _) (slope_integral big))
      (padicNorm.nonneg _) (padicNorm.of_nat _)

private theorem pair_unit {q : ℕ} (big : q+1 < p) (hq : 0 < q) (early : p < q*(q+1)) :
    padicNorm p (((p%q : ℕ) : ℚ) - (p%(q+1) : ℕ)) = 1 := by
  let x := p%q
  let y := p%(q+1)
  have hx : x < q := Nat.mod_lt _ hq
  have hy : y < q+1 := Nat.mod_lt _ (Nat.succ_pos q)
  have cop : q.Coprime (q+1) := by simp [Nat.Coprime,Nat.gcd_self_add_right]
  have neq : x ≠ y := by
    intro same
    have hxq : p ≡ x [MOD q] := by simp [x,Nat.ModEq]
    have hyq : p ≡ x [MOD q+1] := by rw [same]; simp [y,Nat.ModEq]
    have combined := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨hxq,hyq⟩
    have hp_eq := combined.eq_of_lt_of_lt early (by omega : x < q*(q+1))
    omega
  have nd : ¬ (p : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
    intro h
    have eq := (Nat.modEq_iff_dvd.mpr h).eq_of_lt_of_lt (by omega : y < p) (by omega : x < p)
    exact neq eq.symm
  exact_mod_cast (padicNorm.int_eq_one_iff (p := p) ((x : ℤ)-y)).mpr nd

/-- At a high prime before the first complete residue period, the signed cross
term has p-adic norm p. In particular it cannot be zero. -/
theorem cross_norm {H W : ℕ} (hH : 0 < H) (big : H+4 < p)
    (inside : p ≤ W) (onlyOne : W+1 < 2*p) (early : p < (H+3)*(H+4)) :
    padicNorm p (cross H W) = p := by
  let q := H+3
  let f (k : ℕ) := (1 - (base H).value k)*(pair H).value k
  have pg (k : ℕ) : (pair H).value k = ((k%q : ℕ) : ℚ) - (k%(q+1) : ℕ) := by
    rw [pair, ResidueRow.invisiblePair_value]
  have hp := (Fact.out : p.Prime)
  change padicNorm p (IsolatedPrime.charge f W) = _
  apply IsolatedPrime.norm_charge inside onlyOne
  · simp [f,pg]
  · intro k _
    dsimp only [f]
    rw [padicNorm.mul, pg]
    exact product_le_one (padicNorm.sub.trans (max_le (by simp) (base_integral (by omega) _)))
      (padicNorm.nonneg _) (padicNorm.sub.trans (max_le (padicNorm.of_nat _) (padicNorm.of_nat _)))
  · have step := base_prime_step hH hp (by omega : H+1 < p)
    have hq : 1 < q := by dsimp [q]; omega
    have bigger : q+1 < p := big
    have same : (pair H).value p = (pair H).value (p-1) := by
      rw [pg,pg,rem_rises hp hq (by omega),rem_rises hp (by omega : 1 < q+1) bigger]
      push_cast
      ring
    have jump : f p - f (p-1) = -(pair H).value p := by
      dsimp only [f]
      rw [← same, show (base H).value p = (base H).value (p-1)+1 by linarith only [step]]
      ring
    rw [jump,padicNorm.neg,pg]
    exact pair_unit bigger (by omega) early

/-- Every window in this band has a prime in the reduced denominator of its cross term. -/
theorem window_witness {H W : ℕ} (hH : 0 < H) (late : 2*(H+4) ≤ W) (short : W < (H+3)*(H+4)) :
    ∃ p : ℕ, p.Prime ∧ H+4 < p ∧ p ≤ W ∧ W+1 < 2*p ∧ p ∣ (cross H W).den := by
  obtain ⟨p,hp,inside,onlyOne⟩ := IsolatedPrime.upper_prime (W := W) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have big : H+4 < p := by omega
  refine ⟨p,hp,big,inside,onlyOne,IsolatedPrime.dvd_den (p := p) ?_⟩
  rw [cross_norm hH big inside onlyOne (by omega)]
  exact_mod_cast hp.one_lt

theorem cross_ne_zero {H W : ℕ} (hH : 0 < H) (late : 2*(H+4) ≤ W) (short : W < (H+3)*(H+4)) :
    cross H W ≠ 0 := by
  obtain ⟨p,hp,_,_,_,hd⟩ := window_witness hH late short
  intro z
  rw [z] at hd
  exact hp.not_dvd_one hd

end CleanPeaches.PrimeTurn
