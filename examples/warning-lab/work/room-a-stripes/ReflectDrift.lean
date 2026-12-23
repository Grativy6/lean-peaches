import ReflectedSeed

noncomputable section
namespace Stripes.Reflection
open Center Density Run Seeds Moments Finset

variable {a n p k l d i : ℕ}

def fixedLinear (k a d : ℕ) : ℚ :=
  ∑ i ∈ Moments.outside a (tri (d+1)), (w k i:ℚ)/((a:ℚ)-i)

theorem fixed_linear (k a d : ℕ) :
    2^d*fixedLinear k a d = part k a d (cutoff k d) 1 := by
  have sub : Moments.outside a (cutoff k d) ⊆ Moments.outside a (tri (d+1)) :=
    erase_subset_erase _ (range_mono (by unfold cutoff;omega))
  rw [part,sum_subset sub]
  · rw [fixedLinear,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [atom,pow_one,mul_one,← mul_div_assoc,mul_comm]
  · intro i mem skip
    obtain ⟨out,lt⟩ := mem_erase.mp mem
    have above : k < i := by
      by_contra! bad
      exact skip (mem_erase.mpr ⟨out,mem_range_succ_iff.mpr (by
        have := mem_range_succ_iff.mp lt
        unfold cutoff;omega)⟩)
    simp [atom,w,Nat.choose_eq_zero_of_lt above]

theorem chopped (old : 4 ≤ d) (seed : Frequency.Seed k a d) :
    High (moment a k 1-fixedLinear k a d) d := by
  obtain ⟨low,_⟩ := turn_data old seed.1 seed.2.2
  have h := Moments.tail (by omega : 2 ≤ d) (past_tri old) low (by decide : 1 ≤ 3)
  rw [whole,mul_one,← show cutoff k d=min k (tri (d+1)) from rfl,← fixed_linear,← mul_sub] at h
  have order : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have amount : 2*d ≤ tri (d+1) := by
    unfold tri
    have : 4*d ≤ (d+1)*(d+1+1) := by nlinarith
    omega
  exact ((mul_scale order).mp h).of_le (by omega)

theorem drift {x y : ℚ} {u : ℤ}
    (y0 : y≠0) (y1 : y+2^d≠0)
    (cost : High (x/(y*(y+2^d))) u) :
    High (x/(y+2^d)-x/y) ((d:ℤ)+u) := by
  have step : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have eq : x/(y+2^d)-x/y= -(2^d*(x/(y*(y+2^d)))) := by
    field_simp
    ring
  rw [eq]
  exact (step.high.mul cost).neg

theorem regular_second (g : Shape a n p) (k : ℕ) (diff : i ≠ 2) (out : i ≠ a) :
    High ((w k i:ℚ)/((a:ℚ)-i)^2) (-2) := by
  by_cases le : i ≤ k
  · exact g.other_second le diff out
  · simp [High,w,Nat.choose_eq_zero_of_lt (by omega : k < i)]

theorem changed_pole (g : Shape a n p) (old : 4 ≤ d) (lo : a < 2^d)
    (second : High ((w l 2:ℚ)-w k 2) ((p:ℤ)+1))
    (mem : i ∈ Moments.outside a (tri (d+1))) :
    High (((w l i:ℚ)-w k i)/((a:ℚ)+2^d-i)-((w l i:ℚ)-w k i)/((a:ℚ)-i))
      ((d:ℤ)+(1-(p:ℤ))) := by
  obtain ⟨out,short⟩ := mem_erase.mp mem
  have cap := (mem_range_succ_iff.mp short).trans_lt (past_tri old)
  obtain ⟨t,limit,price⟩ := natural_difference out.symm
  have late := limit.trans_lt (Nat.log_lt_of_lt_pow
    (by have := g.size;omega : max a i ≠ 0) (max_lt lo cap))
  have shifted : Exact (((a:ℚ)-i)+2^d) t := by
    rw [show ((a:ℚ)-i)+2^d=a+2^d-(i:ℚ) by ring]
    exact moved_pole price late
  rw [show (a:ℚ)+2^d-i=((a:ℚ)-i)+2^d by ring]
  apply drift price.ne shifted.ne
  by_cases special : i=2
  · subst i
    have same := (show Exact ((a:ℚ)-(2:ℕ)) p by simpa using g.two).unique price
    exact (second.div (price.mul shifted)).of_le (by omega)
  have rates := (regular_second g l special out).sub (regular_second g k special out)
  rw [← sub_div] at rates
  have bare := rates.mul price.sq.high
  rw [div_mul_cancel₀ _ price.sq.ne] at bare
  exact (bare.div (price.mul shifted)).of_le (by have := g.gap;omega)

theorem changed_sum (g : Shape a n p) (old : 4 ≤ d) (lo : a < 2^d)
    (second : High ((w l 2:ℚ)-w k 2) ((p:ℤ)+1)) :
    High (rightSum l a d-rightSum k a d-(fixedLinear l a d-fixedLinear k a d))
      ((d:ℤ)+(1-(p:ℤ))) := by
  rw [rightSum,rightSum,fixedLinear,fixedLinear,← sum_sub_distrib,← sum_sub_distrib,
    ← sum_sub_distrib]
  apply High.sum
  intro i mem
  rw [← sub_div,← sub_div]
  exact changed_pole g old lo second mem

end Stripes.Reflection
