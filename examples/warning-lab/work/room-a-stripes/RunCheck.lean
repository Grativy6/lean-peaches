import RunBorrow

noncomputable section
namespace Stripes.Run
open Center Address Finset Moments

variable {a n p b c k t v e : ℕ}

theorem short_change (small : c < a) (fit : a ≤ k) (enough : t+bits a ≤ c+1)
    (tall : 2*t ≤ a) :
    High (moment a k 1 - ∑ i ∈ range (c+1), (w k i:ℚ)/((a:ℚ)-i)) t := by
  have sub : range (c+1) ⊆ (range (k+1)).erase a := by
    intro i hi
    have := mem_range.mp hi
    exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  simp only [moment,pow_one,← sum_sdiff_eq_sub sub]
  apply High.sum
  intro j hj
  obtain ⟨inside,out⟩ := mem_sdiff.mp hj
  rw [mem_range] at out
  obtain ⟨diff,below⟩ := mem_erase.mp inside
  obtain ⟨m,top,price⟩ := natural_difference diff.symm
  apply ((weight (mem_range_succ_iff.mp below)).div price).high.of_le
  rcases lt_or_gt_of_ne diff with l|r
  · rw [max_eq_left l.le] at top
    unfold bits at enough
    omega
  · rw [max_eq_right r.le] at top
    have := Lift.log_bound (by omega : 0 < j)
    omega

/-- A low word above the address blocks all smaller representatives
    of its parity by exact agreement length. -/
def pass (a p b k e c t v : ℕ) : Bool :=
  let stage0 := stage k a 0 c
  decide (a ≤ k ∧ k < 2^e ∧ k%2=b ∧ e ≥ 1 ∧ e+1=t+p ∧
    t ≤ a-bits a-2 ∧ c < a ∧ t+bits a ≤ c+1 ∧ 2*t ≤ a ∧
    (2:ℤ)^(v+t) ∣ stage0.1.a ∧ ¬ (2:ℤ)^(v+1) ∣ stage0.2.1.a)

def Blocks (a b : ℕ) : Prop :=
  ∀ y, y < a → y%2=b → ¬ High (moment a y 1) ((a-bits a-2:ℕ):ℤ)

theorem pass_sound (g : Shape a n p) (test : pass a p b k e c t v) : Blocks a b := by
  simp only [pass,decide_eq_true_eq,stage_eq,first,onDisk_coeff,Polynomial.taylor_coeff_zero,
    pow_zero,mul_one] at test
  obtain ⟨fit,lt,rem,_,price,low,small,enough,tall,num,den⟩ := test
  obtain ⟨m,exactD⟩ := OrderTwo.exists_of_ne (show (base c).eval (a:ℤ)≠0 by
    intro z;exact den (by rw [z];simp))
  have cheap : m ≤ v := by
    by_contra! more
    exact den (dvd_trans (pow_dvd_pow _ more) exactD.lower)
  have value := (high_int.mpr num).div (of_order exactD)
  rw [← scaled _ _ _ small,mul_div_cancel_right₀ _ (of_order exactD).ne] at value
  have near : High (moment a k 1) t := by
    have extra := short_change small fit enough tall
    simpa using extra.add (value.of_le (by omega : (t:ℤ) ≤ ((v+t:ℕ):ℤ)-m))
  intro y short ry high
  have same := g.reflect (ry.trans rem.symm) (e:=e)
  have h := same.mp ((near.sub (high.of_le (by omega : (t:ℤ) ≤ ((a-bits a-2:ℕ):ℤ)))).of_le
    (by omega))
  rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by omega : y<2^e)] at h
  omega

theorem blocks_both (one : Blocks a 0) (two : Blocks a 1) : RowTest a := by
  intro y small
  rcases (show y%2=0 ∨ y%2=1 by omega) with h|h
  · exact one y small h
  · exact two y small h

end Stripes.Run
