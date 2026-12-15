import Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! If the discrepancy has lost little through time one, it cannot
suddenly lose a large fraction in a later interval through time three. -/
noncomputable section
namespace RingLab.SharedPressure
open Real Set RingLab.Mixture RingLab.Gauge
variable {ι : Type} [Fintype ι] (c a : ι → ℝ) {s t u v : ℝ}

theorem time_ratio (hu : u ∈ Ioo (0:ℝ) (1/3)) (hv : v ∈ Ioo (2/3:ℝ) 1)
    (ht : t ∈ Icc (1:ℝ) 3) : log (t-u) - log (v-u) < 9/4 := by
  have p : 0 < v-u := by linarith [hu.2,hv.1]
  have q : 0 < t-u := by linarith [ht.1,hu.2]
  have r : (9:ℝ) < exp (9/4) := by
    rw [show (9:ℝ)/4=1+1+1/4 by norm_num,exp_add,exp_add]
    have x : (2.71:ℝ) < exp 1 := by linarith [exp_one_gt_d9]
    have y := mul_self_le_mul_self (by norm_num) x.le
    have z : (1.25:ℝ) ≤ exp (1/4) := by linarith [add_one_le_exp ((1:ℝ)/4)]
    linarith only [mul_le_mul y z (by norm_num) (by positivity)]
  rw [← log_div q.ne' p.ne',log_lt_iff_lt_exp (div_pos q p)]
  apply lt_trans _ r
  rw [div_lt_iff₀ p]
  linarith [hu.1,hu.2,hv.1,ht.2]

theorem center_change (ha : ∀ i, 0<a i) (hu : u ∈ Ioo (0:ℝ) (1/3))
    (hv : v ∈ Ioo (2/3:ℝ) 1) (ht : t ∈ Icc (1:ℝ) 3) :
    (h c a t - h c a v)^2 ≤ j c a u := by
  have p : 0 < v-u := by linarith [hu.2,hv.1]
  have q : 0 < t-u := by linarith [ht.1,hu.2]
  have order : log (v-u) < log (t-u) := log_lt_log p (by linarith [ht.1,hv.2])
  let f := fun y : ℝ => h c a (u+exp y)
  let d := fun y : ℝ => changeH c a (u+exp y)*exp y
  have rate (y : ℝ) : HasDerivAt f (d y) y := by
    have pos : 0 ≤ u+exp y := add_nonneg hu.1.le (exp_pos _).le
    have step : HasDerivAt (fun x => u+exp x) (exp y) y := by
      simpa only [zero_add] using (hasDerivAt_const y u).fun_add (hasDerivAt_exp y)
    exact (h_rate c a ha pos).comp y step
  obtain ⟨y,_,eq⟩ := exists_hasDerivAt_eq_slope f d order
    (fun x _ => (rate x).continuousAt.continuousWithinAt) (fun x _ => rate x)
  dsimp only [f,d] at eq
  rw [exp_log q,exp_log p,show u+(t-u) = t by ring,show u+(v-u) = v by ring,
      eq_div_iff (sub_pos.mpr order).ne'] at eq
  have m := slope c a ha hu.1.le (show u<u+exp y by linarith [exp_pos y])
  rw [add_sub_cancel_left] at m
  have small := pow_le_pow_left₀ (sub_pos.mpr order).le (time_ratio hu hv ht).le 2
  rw [← eq,mul_pow]
  apply (mul_le_mul m small (sq_nonneg _) (mul_nonneg (by norm_num)
    (j_nonneg c a ha hu.1.le))).trans
  linarith only [j_nonneg c a ha hu.1.le]

theorem rate_point (ha : ∀ i, 0<a i) (hs : 0 ≤ s) (ord : s<t) :
    ∃ x ∈ Ioo s t, well (g c a (1/2)) s - well (g c a (1/2)) t = (t-s)*loss c a x := by
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope (pressure c a) (fun y => -loss c a y) ord
    (fun y hy => (derivative c a ha (hs.trans hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => derivative c a ha (hs.trans hy.1.le))
  refine ⟨x,hx,?_⟩
  rw [actual c a ha (hs.trans ord.le),actual c a ha hs,eq_div_iff (sub_pos.mpr ord).ne'] at eq
  linarith only [eq]

theorem rate_cap (ha : ∀ i, 0<a i) (ht : t ∈ Icc (1:ℝ) 3) :
    loss c a t ≤ 6*(well (g c a (1/2)) 0 - well (g c a (1/2)) 1) := by
  obtain ⟨u,hu,eu⟩ := rate_point c a ha (by norm_num : (0:ℝ)≤0)
    (by norm_num : (0:ℝ)<1/3)
  obtain ⟨v,hv,ev⟩ := rate_point c a ha (by norm_num : (0:ℝ)≤2/3)
    (by norm_num : (2/3:ℝ)<1)
  have gap := FiniteWidth.contract c a ha (by norm_num : (0:ℝ)≤1/3)
    (by norm_num : (1/3:ℝ)≤2/3)
  have mono : j c a t ≤ j c a v :=
    decreasing_j c a ha (by exact show 0≤v by linarith [hv.1])
      (by exact show 0≤t by linarith [ht.1]) (by linarith [hv.2,ht.1])
  have v0 := j_nonneg c a ha (by linarith [hv.1] : 0≤v)
  have ht' := center_change c a ha hu hv ht
  unfold loss at eu ev ⊢
  linarith only [eu,ev,mono,gap,v0,sq_nonneg (h c a u),ht',
    sq_nonneg (h c a t-2*h c a v)]

theorem late_loss {F : Flow} (real : Realized F)
    (start : 1 ≤ s) (ord : s<t) (last : t ≤ 3) :
    well F s - well F t ≤ 6*(t-s)*(well F 0-well F 1) := by
  obtain ⟨ι,fi,C,A,ha,rfl⟩ := real
  obtain ⟨x,hx,eq⟩ := rate_point C A ha (by linarith : 0≤s) ord
  have p := rate_cap C A ha (show x ∈ Icc (1:ℝ) 3 from
    ⟨start.trans hx.1.le,hx.2.le.trans last⟩)
  linarith only [eq,mul_le_mul_of_nonneg_left p (sub_pos.mpr ord).le]

#print axioms time_ratio
#print axioms center_change
#print axioms rate_point
#print axioms rate_cap
#print axioms late_loss
end RingLab.SharedPressure
