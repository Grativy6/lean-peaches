import OneBlock
noncomputable section
namespace Window.PowerGap
open Finset

open scoped Classical
variable {N B T x d y u : ℕ}

/-- A start at which a short rational step would make the grid too coarse. -/
def rare (N d B T x : ℕ) := ∃ q a, Close B N (d*x^2) q a ∧ q<T

def loss (N d B T x y : ℕ) := ((Ico x y).filter (rare N d B T)).card

theorem loss_add (N d B T : ℕ) (lo : x≤u) (hi : u≤y) :
    loss N d B T x y=loss N d B T x u+loss N d B T u y := by
  unfold loss
  rw [←Ico_union_Ico_eq_Ico lo hi,filter_union,card_union_of_disjoint]
  exact (Ico_disjoint_Ico_consecutive x u y).mono (filter_subset ..) (filter_subset ..)

theorem step_cost (px : 0<x) (pd : 0<d) (big : 0<B)
    (room : B^3*N≤d*x^3) (T : ℕ) :
    ∃ q : ℕ, 0<q ∧ q≤B ∧ (T:ℚ) * |∑ i∈Ico x (x+q),bias N d i| ≤
      9*q + T*(loss N d B T x (x+q):ℚ) := by
  by_cases slow : rare N d B T x
  · have one : x∈(Ico x (x+1)).filter (rare N d B T) :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_self _⟩,slow⟩
    have paid : (1:ℚ) ≤ loss N d B T x (x+1) := by
      exact_mod_cast (card_pos.mpr ⟨_,one⟩)
    refine ⟨1,by decide,big,?_⟩
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,sum_range_one,add_zero]
    exact (mul_le_mul_of_nonneg_left ((bias_limit N pd px).trans paid)
      (Nat.cast_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨q,a,h⟩ := raw (by positivity : 0<d*x^2) big N
  obtain ⟨q,a,h,c⟩ := reduced h
  have lo : T≤q := by
    by_contra! lt;exact slow ⟨q,a,h,lt⟩
  refine ⟨q,h.positive,h.fits,?_⟩
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  have e : (T:ℚ)≤q := by exact_mod_cast lo
  have bound := mul_le_mul_of_nonneg_left (chunk h c pd px room) (Nat.cast_nonneg T : (0:ℚ)≤T)
  exact bound.trans ((by linarith : (T:ℚ)*9≤9*q).trans (le_add_of_nonneg_right (by positivity)))

theorem sweep (px : 0<x) (pd : 0<d) (big : 0<B)
    (room : B^3*N≤d*x^3) (T m : ℕ) :
    (T:ℚ)*|∑ i∈Ico x (x+m),bias N d i| ≤ 9*m + T*(loss N d B T x (x+m)+B:ℚ) := by
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    by_cases endNow : m<B
    · have e : |∑ i∈Ico x (x+m),bias N d i| ≤ (m:ℚ) := by
        apply le_trans (abs_sum_le_sum_abs ..)
        apply le_trans (sum_le_sum (fun i hi => bias_limit N pd
          (px.trans_le (mem_Ico.mp hi).1)))
        simp
      have t : (m:ℚ)≤B := by exact_mod_cast endNow.le
      apply le_trans (mul_le_mul_of_nonneg_left (e.trans t) (Nat.cast_nonneg _))
      rw [mul_add];linarith [mul_nonneg (Nat.cast_nonneg T : (0:ℚ)≤T)
        (Nat.cast_nonneg (loss N d B T x (x+m)))]
    obtain ⟨q,pq,le,start⟩ := step_cost px pd big room T
    have qm : q≤m := by omega
    have tail := ih (m-q) (by omega) (by omega : 0<x+q)
      (room.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right x q) _)))
    rw [show x+q+(m-q)=x+m by omega] at tail
    have eq : x+q≤x+m := by omega
    rw [←sum_Ico_consecutive _ (Nat.le_add_right x q) eq,
        loss_add N d B T (Nat.le_add_right x q) eq,Nat.cast_add]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg _))
    rw [Nat.cast_sub qm] at tail
    linarith

end Window.PowerGap
