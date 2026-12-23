import RunValue

noncomputable section
namespace Stripes.Run
open Center Density Frequency Moments Seeds Finset

variable {a n p k b N j t d e q : ℕ}

theorem moved_pole (old : Exact ((a:ℚ)-j) t) (small : t < d) :
    Exact ((a:ℚ)+2^d-j) t := by
  have extra : High ((2:ℚ)^d) ((t:ℤ)+1) := by
    have h := (pow_cost d 1).high
    rw [mul_one] at h
    exact h.of_le (by omega)
  rw [show (a:ℚ)+2^d-j=(a-j:ℚ)+2^d by ring]
  exact old.add extra

theorem Shape.new_term (g : Shape a n p) (old : 4 ≤ d) (lo : a < 2^d)
    (le : b ≤ k) (dv : 2^e ∣ k-b) (diff : j ≠ 2) (mem : j ∈ Moments.outside a (tri (d+1))) :
    High (((w k j:ℚ)-w b j)/((a:ℚ)+2^d-j)) ((e:ℤ)+1-p+1) := by
  obtain ⟨out,short⟩ := mem_erase.mp mem
  have cap := (mem_range_succ_iff.mp short).trans_lt (past_tri old)
  obtain ⟨t,limit,price⟩ := natural_difference out.symm
  have late := limit.trans_lt (Nat.log_lt_of_lt_pow
    (by have := g.size;omega : max a j ≠ 0) (max_lt lo cap))
  have paid := g.other_change le dv diff out
  have full := paid.mul price.high
  rw [div_mul_cancel₀ _ price.ne] at full
  exact (full.div (moved_pole price late)).of_le (by omega)

theorem Shape.new_sum (g : Shape a n p) (old : 4 ≤ d) (lo : a < 2^d)
    (b : ℕ) (low : 1 ≤ e) (h : OrderTwo e (N:ℤ)) :
    Exact (rightSum (N+b) a d-rightSum b a d) ((e:ℤ)+1-p) := by
  have charge := tri_mono (by omega : 5 ≤ d+1)
  have bound : tri 5=15 := by decide
  have inside : 2 ∈ Moments.outside a (tri (d+1)) :=
    mem_erase.mpr ⟨by have := g.size;omega,mem_range_succ_iff.mpr (by omega)⟩
  have dv : 2^e ∣ N := by exact_mod_cast h.lower
  rw [rightSum,rightSum,← sum_sub_distrib,← add_sum_erase _ _ inside]
  apply Exact.add
  · have two : Exact ((a:ℚ)-(2:ℕ)) p := by simpa using g.two
    rw [← sub_div]
    exact (second_change b low h).div (moved_pole two (g.length.trans_le (g.depth_bound lo)))
  · apply High.sum
    intro j hj
    obtain ⟨diff,rest⟩ := mem_erase.mp hj
    rw [← sub_div]
    exact g.new_term old lo (by omega) (by simpa) diff rest

/-- On the selected input class, changing bit width+q changes the
    right value at exactly bit C+q. This uses the actual finite sum. -/
theorem Shape.motion (g : Shape a n p) (test : RowTest a) (one : Qualifies b a p)
    (jump : OrderTwo (width b a p+q) (N:ℤ)) :
    Exact (rightValue (N+b) a (level b a p) - rightValue b a (level b a p))
      ((cost b a:ℤ)+q) := by
  have step := g.mature b
  have old : 4 ≤ level b a p := by have := g.gap;have := g.length;omega
  have lo := (g.restrictions b).2.2
  obtain ⟨price,low⟩ := g.width_eq b
  have lin := (pow_cost (level b a p) 1).mul (g.new_sum old lo b (by omega) jump)
  rw [mul_one,show (level b a p:ℤ)*(1:ℕ)+(((width b a p+q:ℕ):ℤ)+1-p) =
      (cost b a:ℤ)+q by unfold target at price;omega] at lin
  have keep := constant_move (g.inside test one.1 one.2) jump.lower
  rw [rightValue,rightValue,add_sub_add_comm,← mul_sub,add_comm]
  exact lin.add keep

end Stripes.Run
