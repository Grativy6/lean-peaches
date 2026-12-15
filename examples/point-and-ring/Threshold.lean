import Reader
import Mathlib.Analysis.Complex.ExponentialBounds

/-! One real threshold separates the two example energies after the
auto-scaled movies have lost the distinction. It still loses the spin. -/
noncomputable section
namespace RingLab
open Real CleanPeaches.Layer

def movie (w : Start) (t q : Set.Ici (0:ℝ)) := speeds w t q / V2 t w

theorem same_movie : movie twiceRun = movie unitRun := by
  funext t q
  have h : speeds twiceRun t q = 4*speeds unitRun t q := by
    simp only [speeds,twiceRun,unitRun,speedSq,ω];ring
  have p : V2 t twiceRun = 4*V2 t unitRun := by
    simp only [V2,twiceRun,unitRun,peakSq];ring
  rw [movie,movie,h,p,mul_div_mul_left _ _ (by norm_num : (4:ℝ)≠0)]

theorem gate :
    seen (1/50) 3 unitRun = none ∧ seen (1/50) 3 twiceRun = some 4 ∧
    seen (1/50) 3 reverseRun = none := by
  have small : V2 3 unitRun < (1/50:ℝ)^2 := by
    norm_num [V2,unitRun,width,peakSq,exp_neg]
    have h := Real.exp_one_gt_d9
    field_simp
    linarith
  have big : (1/50:ℝ)^2 ≤ V2 3 twiceRun := by
    norm_num [V2,twiceRun,unitRun,width,peakSq,exp_neg]
    have h := Real.exp_one_lt_three
    field_simp
    linarith
  have same : V2 3 reverseRun = V2 3 unitRun := by norm_num [V2,peakSq,reverseRun,unitRun,width]
  refine ⟨hidden _ small,?_,hidden _ (same.trans_lt small)⟩
  rw [seen,if_pos big]
  exact congrArg some sample.2.1

/-- A missing detection can coexist with a known nonzero energy. -/
theorem live_below_threshold : seen (1/50) 3 unitRun = none ∧ 0 < E 3 unitRun := by
  exact ⟨gate.1, by norm_num [E,energy,unitRun,width]; positivity⟩

theorem unknown_spin : OpenAt (seen (1/50) 3) blank spin unitRun := by
  exact (that_does_not_follow (r:=blank) (P:=spin) (gate.1.trans gate.2.2.symm) rfl
    (by norm_num [spin,unitRun]) (by norm_num [spin,reverseRun,unitRun])).1

end RingLab
