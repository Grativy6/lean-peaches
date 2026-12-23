import HighOnes

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u C D W : ℕ} {β : ℤ}

theorem Prefix.original (p : Prefix A a n) : Dominant a 3 := by
  have base := p.base
  refine higher ten_shape (d:=7) (by decide) (by omega) (by omega) ?_ ?_
  · rcases base with rfl|rfl|rfl <;> decide
  intro u _ price
  have upper : u ≤ 7 := by
    by_contra! more
    have high := (high_int (h:=8) (n:=(a:ℤ)-10)).mp
      (by simpa using price.high.of_le (by omega : ((8:ℕ):ℤ) ≤ u))
    omega
  rw [show Nat.log 2 10=3 by decide]
  omega

/-- For the higher addresses only terms beyond the first 27 remain
    to be bounded. This gives both the omitted tail and the margin
    needed for the one-bit motion of the first sum. -/
theorem Prefix.late (p : Prefix A a n) (le : 27 ≤ j)
    (price : Exact ((A:ℚ)-j) u) :
    u+17 ≤ j ∧ 2*u+3 ≤ j ∧ Nat.log 2 j+u+2 ≤ j+3 := by
  have l := Lift.log_bound (by omega : 0 < j)
  by_cases eq : j=a
  · subst j
    have diff : A≠a := fun h => price.ne (by rw [h];simp)
    have := price.unique (p.center diff)
    have := p.limits
    omega
  have := three_log j
  rcases p.other eq price with low|high <;> omega

theorem Prefix.dominant (p : Prefix A a n) : Dominant A 3 := by
  have := p.limits
  refine ⟨by omega,by decide,?_,?_⟩
  · simpa using (p.shift (j:=2) (u:=3) (by decide) (by simpa using p.original.second))
  intro j u pos diff away price
  by_cases small : j < 27
  · obtain ⟨v,_,old,new⟩ := p.short_order small
    have same := price.unique new
    have := p.original.margin j v pos diff (by omega) old
    omega
  exact (p.late (by omega) price).2.2

def sampleSum (a k i : ℕ) := ∑ j ∈ range 27, (w k j:ℚ)/((a:ℚ)-j)^i

theorem Prefix.tail (p : Prefix A a n) (k : ℕ) :
    High (moment A k 1 - sampleSum A k 1) 17 ∧
    High (moment A k 2 - sampleSum A k 2) 3 := by
  have attr := p.limits
  have sub : range 27 ⊆ (range (max k 26+1)).erase A := by
    intro j h
    have := mem_range.mp h
    exact mem_erase.mpr ⟨by omega,mem_range_succ_iff.mpr (by omega)⟩
  rw [sampleSum,sampleSum,more_terms _ _ _ (le_max_left k 26),
    more_terms _ _ 2 (le_max_left k 26),← sum_sdiff_eq_sub sub,← sum_sdiff_eq_sub sub]
  constructor <;> apply High.sum <;> intro j hj
  · obtain ⟨inside,out⟩ := mem_sdiff.mp hj
    rw [mem_range] at out
    obtain ⟨diff,top⟩ := mem_erase.mp inside
    have hi := mem_range_succ_iff.mp top
    obtain ⟨u,_,price⟩ := natural_difference diff.symm
    have := p.late (by omega) price
    rw [pow_one]
    exact ((weight (by omega : j ≤ k)).div price).high.of_le (by omega)
  obtain ⟨inside,out⟩ := mem_sdiff.mp hj
  rw [mem_range] at out
  obtain ⟨diff,top⟩ := mem_erase.mp inside
  have hi := mem_range_succ_iff.mp top
  obtain ⟨u,_,price⟩ := natural_difference diff.symm
  have := p.late (by omega) price
  exact ((weight (by omega : j ≤ k)).div price.sq).high.of_le (by omega)

theorem Prefix.shift_sum (p : Prefix A a n) (k : ℕ) :
    High (sampleSum A k 1-sampleSum a k 1) 17 ∧
    High (sampleSum A k 2-sampleSum a k 2) 3 := by
  have step : High ((a:ℚ)-A) 40 := by
    rcases eq_or_ne A a with eq|ne
    · rw [eq,sub_self];exact Or.inl rfl
    simpa only [neg_sub] using (p.center ne).high.neg
  have wt (j : ℕ) : High (w k j:ℚ) 0 :=
    high_int.mpr (by simp : (2:ℤ)^0 ∣ w k j)
  unfold sampleSum
  rw [← sum_sub_distrib,← sum_sub_distrib]
  constructor <;> apply High.sum <;> intro j hj
  · obtain ⟨u,le,left,right⟩ := p.short_order (mem_range.mp hj)
    rw [pow_one,pow_one,div_sub_div _ _ right.ne left.ne,mul_comm ((A:ℚ)-j) (w k j:ℚ),← mul_sub,sub_sub_sub_cancel_right]
    exact ((wt j |>.mul step).div (right.mul left)).of_le (by omega)
  obtain ⟨u,le,left,right⟩ := p.short_order (mem_range.mp hj)
  have diff : High (((a:ℚ)-j)^2-((A:ℚ)-j)^2) 40 := by
    rw [sq_sub_sq,sub_sub_sub_cancel_right]
    exact ((left.high.add right.high).mul step).of_le (by omega)
  rw [div_sub_div _ _ right.sq.ne left.sq.ne,mul_comm (((A:ℚ)-j)^2) (w k j:ℚ),← mul_sub]
  exact (((wt j).mul diff).div (right.sq.mul left.sq)).of_le (by omega)

end Stripes.Lifted
