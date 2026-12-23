import AfterTransfer

noncomputable section
namespace Stripes.Continue
open Center Density Frequency Finset Moments Run

variable {k l a n p d N r i y j b q : ℕ}

theorem shifted {t : ℕ} (old : Exact ((a:ℚ)-j) t) (low : t < d) (y : ℕ) :
    Exact ((a:ℚ)+2^d*y-j) t := by
  have big : High (y:ℚ) 0 := Or.inr (by rw [nat_cost];omega)
  have add : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  rw [show (a:ℚ)+2^d*y-j=(a-j:ℚ)+2^d*y by ring]
  exact old.add ((add.high.mul big).of_le (by omega))

theorem other_term (g : Shape a n p) (lo : a < 2^d) (short : N < 2^d)
    (le : b ≤ k) (dv : 2^r ∣ k-b) (diff : j ≠ 2)
    (mem : j ∈ Moments.outside a N) (y : ℕ) :
    High (((w k j:ℚ)-w b j)/((a:ℚ)+2^d*y-j)) ((r:ℤ)+1-p+1) := by
  obtain ⟨out,cap⟩ := mem_erase.mp mem
  have lt := (mem_range_succ_iff.mp cap).trans_lt short
  obtain ⟨u,limit,price⟩ := natural_difference out.symm
  have below := limit.trans_lt (Nat.log_lt_of_lt_pow
    (by have := g.size;omega : max a j ≠ 0) (max_lt lo lt))
  have full := (g.other_change le dv diff out).mul price.high
  rw [div_mul_cancel₀ _ price.ne] at full
  exact (full.div (shifted price below y)).of_le (by omega)

/-- At any fixed y, the j=2 summand alone determines the first
    changing bit of the regular sum. -/
theorem first_motion (g : Shape a n p) (lo : a < 2^d)
    (fit : 2 ≤ N) (short : N < 2^d) (k y : ℕ)
    (low : 1 ≤ r) (jump : OrderTwo r (l:ℤ)) :
    Exact (regular (l+k) a d N y - regular k a d N y) ((r:ℤ)+1-p) := by
  have inside : 2 ∈ Moments.outside a N :=
    mem_erase.mpr ⟨by have := g.size;omega,mem_range_succ_iff.mpr fit⟩
  have dv : 2^r ∣ l := by exact_mod_cast jump.lower
  rw [regular,regular,← sum_sub_distrib,← add_sum_erase _ _ inside]
  apply Exact.add
  · rw [← sub_div]
    have two : Exact ((a:ℚ)-(2:ℕ)) p := by simpa using g.two
    exact (second_change k low jump).div (shifted two (g.length.trans_le (g.depth_bound lo)) y)
  · apply High.sum
    intro j h
    obtain ⟨diff,rest⟩ := mem_erase.mp h
    rw [← sub_div]
    exact other_term g lo short (by omega) (by simpa) diff rest _

theorem Transfer.motion (t : Transfer k a n p d) (fit : 2 ≤ N) (short : N < 2^d)
    (odd : Odd y) (jump : OrderTwo (d+q) (l:ℤ)) :
    Exact (read (l+k) a d N y-read k a d N y) ((baseOrder d p+2+q:ℕ):ℤ) := by
  obtain ⟨late,cheap,_,le,high⟩ := t.terms
  have power : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have move := power.mul (first_motion t.shape t.seed.1 fit short k y (by omega) jump)
  have inside := t.shape.inside t.shape.all_rows le high
  have dv : (2:ℤ)^(Run.width k a p+(2+q)) ∣ (l:ℤ) := by
    rw [t.price.2,show d-2+(2+q)=d+q by omega];exact jump.lower
  have fixed := (constant_move inside dv).div (odd_price odd)
  rw [t.price.1] at fixed
  rw [show (d:ℤ)+(((d+q:ℕ):ℤ)+1-p)=((baseOrder d p+2+q:ℕ):ℤ)
    by unfold baseOrder;omega] at move
  rw [read,read,add_sub_add_comm,← mul_sub,← sub_div,add_comm]
  exact move.add (fixed.of_le (by omega))

end Stripes.Continue
