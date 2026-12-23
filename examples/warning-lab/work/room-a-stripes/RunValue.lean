import RunWeight

noncomputable section
namespace Stripes.Run
open Polynomial Center Density Frequency Moments Seeds Finset

variable {a n p k d m : ℕ}

/-- Evaluate at the actual right address, with the term at a
    separated. The cutoff is fixed independently of the allowance. -/
def rightSum (k a d : ℕ) : ℚ :=
  ∑ j ∈ Moments.outside a (tri (d+1)), (w k j:ℚ)/((a:ℚ)+2^d-j)

def rightValue (k a d : ℕ) : ℚ := (w k a:ℚ)+2^d*rightSum k a d

theorem at_one (P : ℤ[X]) (a d : ℕ) :
    (onDisk a d P).eval 1=P.eval ((a+2^d:ℕ):ℤ) := by
  simp [onDisk,eval_comp]

theorem fixed_sum (k a d : ℕ) : rightSum k a d =
    ∑ j ∈ Moments.outside a (cutoff k d), (w k j:ℚ)/((a:ℚ)+2^d-j) := by
  have sub : Moments.outside a (cutoff k d) ⊆ Moments.outside a (tri (d+1)) :=
    erase_subset_erase _ (range_mono (by unfold cutoff;omega))
  symm
  apply sum_subset sub
  intro i mem skip
  obtain ⟨out,lt⟩ := mem_erase.mp mem
  have above : k < i := by
    by_contra! bad
    exact skip (mem_erase.mpr ⟨out,mem_range_succ_iff.mpr (by
      have := mem_range_succ_iff.mp lt
      unfold cutoff;omega)⟩)
  simp [w,Nat.choose_eq_zero_of_lt above]

theorem right_eq (old : 4 ≤ d) (low : a ≤ cutoff k d) :
    (((localPoly k a d).eval 1:ℤ):ℚ) =
      (((rest a d (cutoff k d)).eval 1:ℤ):ℚ) * rightValue k a d := by
  have small := past_tri old
  have bound : cutoff k d < a+2^d := by unfold cutoff;omega
  have base := congrArg (eval (1:ℤ)) (rest_eq low d)
  rw [at_one,eval_mul,eval_mul,eval_C,eval_X,mul_one] at base
  rw [localPoly,at_one,← scaled _ _ _ bound,base,
    ← add_sum_erase _ _ (mem_range_succ_iff.mpr low),rightValue,fixed_sum,Moments.outside]
  push_cast
  rw [add_sub_cancel_left,add_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity : (2:ℚ)^d ≠ 0)]
  ring

theorem Shape.value_cost (g : Shape a n p) (hit : Seed k a d) :
    High (rightValue k a d) (2*(d:ℤ)-p-1) ∧
    (Pays k a d ↔ ¬High (rightValue k a d) (2*(d:ℤ)-p-1+2)) := by
  have old : 4 ≤ d := by have := g.depth_bound hit.1;have := g.length;have := g.gap;omega
  obtain ⟨le,_,high⟩ := (g.criterion hit.1).mp hit
  have second := (g.second (high.of_le (g.restrictions k).1)).eq
  have low : a ≤ cutoff k d := (turn_data old hit.1 hit.2.2).1
  have cut : cutoff k d < 2^d := lt_of_le_of_lt (min_le_right _ _) (past_tri old)
  obtain ⟨s,unit,price⟩ := rest_layer hit.1 low cut
  have atRest := of_order (unit_eval unit 1)
  rw [Nat.cast_one] at atRest
  have order : (content k a d:ℤ) = s + (2*(d:ℤ)-p-1) := by
    have := g.depth_bound hit.1
    have := g.length
    rw [Seeds.content,price,second]
    omega
  have eq (j : ℕ) : (2:ℤ)^(content k a d+j) ∣ (localPoly k a d).eval 1 ↔
      High (rightValue k a d) (2*(d:ℤ)-p-1+j) := by
    rw [← high_int,right_eq old low,mul_scale atRest,Nat.cast_add,order]
    ring_nf
  have basic := Polynomial.eval_dvd (x:=1) (read_content old hit).divides
  rw [eval_C] at basic
  refine ⟨?_,?_⟩
  · simpa using (eq 0).mp basic
  · simpa only [Pays,Nat.cast_ofNat] using not_congr (eq 2)

end Stripes.Run
