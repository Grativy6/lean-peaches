import clients.Smoothed

/-! On the fitted prefix the averaged step is piecewise affine. Its
measurement has the same nonzero leading factor as the original step. -/
noncomputable section
namespace CleanPeaches.Smoothed
open Pulse MeasureTheory Complex Set Filter

def window (x : ℝ) := (Ici x).indicator (fun _ : ℝ ↦ (1:ℂ))

theorem window_int (x : ℝ) : IntervalIntegrable (window x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (integrableOn_const (by simp [Real.volume_Ioc])).indicator measurableSet_Ici

theorem window_mass {x : ℝ} (p : 0 < x) :
    (∫ t in (0:ℝ)..1, window x t) = (max (1-x) 0 : ℝ) := by
  have sets : Ioc 0 1 ∩ Ici x = Icc x 1 := by
    ext t
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨p.trans_le h.1,h.2⟩,h.1⟩⟩
  rw [intervalIntegral.integral_of_le zero_le_one,window,setIntegral_indicator measurableSet_Ici,
    sets,setIntegral_const,Real.volume_real_Icc,Complex.real_smul,mul_one]

theorem stripes {N : ℕ} (large : 2 ≤ N) {x t : ℝ} (low : 1/(N:ℝ) < x)
    (pt : 0 < t) (top : t ≤ 1) :
    (∑ d ∈ Finset.Ioc 0 N, atom d * stripe (d*x) t) =
      window x t - 2*window (2*x) t := by
  have xp : 0 < x := lt_trans (by positivity) low
  by_cases small : t < x
  · have empty (d : ℕ) (hd : d ∈ Finset.Ioc 0 N) : atom d * stripe (d*x) t = 0 := by
      have ge : (1:ℝ) ≤ d := Nat.one_le_cast.mpr (Finset.mem_Ioc.mp hd).1
      have high : 1 < d*x/t := by
        rw [lt_div_iff₀ pt,one_mul]
        exact small.trans_le (le_mul_of_one_le_left xp.le ge)
      simp [stripe,bit,sensor_of_one_lt high]
    rw [Finset.sum_eq_zero empty]
    simp [window,not_le.mpr small,show ¬ 2*x ≤ t by linarith]
  have le := not_lt.mp small
  have after : 1/(N:ℝ) < x/t := low.trans_le (le_div_self xp.le pt top)
  have eq := pulse_sum large after ((div_le_one pt).mpr le)
  simp only [stripe,mul_div_assoc]
  rw [eq,window,indicator_of_mem (show t ∈ Ici x from le),window]
  by_cases h : 2*x ≤ t
  · have lt : ¬1/2 < x/t := by
      rw [not_lt,div_le_iff₀ pt]
      linarith
    rw [indicator_of_mem (show t ∈ Ici (2*x) from h),ite_eq_right lt]
    norm_num
  · have lt : 1/2 < x/t := by
      rw [lt_div_iff₀ pt]
      linarith
    rw [indicator_of_notMem (show t ∉ Ici (2*x) from h),ite_eq_left lt]
    norm_num

theorem average_sum {N : ℕ} (large : 2 ≤ N) {x : ℝ}
    (low : 1/(N:ℝ) < x) (high : x ≤ 1) :
    (∑ d ∈ Finset.Ioc 0 N, atom d * average (d*x)) =
      if x ≤ 1/2 then -1+3*(x:ℂ) else 1-(x:ℂ) := by
  have xp : 0 < x := lt_trans (by positivity) low
  have swap : (∫ t in (0:ℝ)..1, ∑ d ∈ Finset.Ioc 0 N, atom d * stripe (d*x) t) =
      ∑ d ∈ Finset.Ioc 0 N, atom d * average (d*x) := by
    rw [intervalIntegral.integral_finsetSum (f:=fun (d : ℕ) t ↦ atom d * stripe (d*x) t)
      (fun d _ ↦ (stripe_integrable (d*x) 0 1).const_mul (atom d))]
    simp only [average,intervalIntegral.integral_const_mul]
  rw [← swap]
  have eq : (∫ t in (0:ℝ)..1, ∑ d ∈ Finset.Ioc 0 N, atom d * stripe (d*x) t) =
      ∫ t in (0:ℝ)..1, window x t - 2 * window (2*x) t := by
    apply intervalIntegral.integral_congr_ae
    refine .of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact stripes large low ht.1 ht.2
  rw [eq,intervalIntegral.integral_sub (window_int x) ((window_int (2*x)).const_mul _),
    intervalIntegral.integral_const_mul,window_mass xp,
    window_mass (by positivity : 0 < 2*x),max_eq_left (sub_nonneg.mpr high)]
  split
  · rw [max_eq_left (by linarith : 0 ≤ 1-2*x)]
    push_cast
    ring
  · rw [max_eq_right (by linarith : 1-2*x ≤ 0)]
    push_cast
    ring

theorem affine {s : ℂ} (p : 0 < s.re) (a b : ℝ) (z w : ℂ) :
    (∫ x in a..b, wave s x * (z+w*(x:ℂ))) =
    z * (((b:ℂ)^s-(a:ℂ)^s)/s) + w * (((b:ℂ)^(s+1)-(a:ℂ)^(s+1))/(s+1)) := by
  have eq (x : ℝ) : wave s x * (z+w*(x:ℂ)) = z * wave s x + w * wave (s+1) x := by
    by_cases nz : x = 0
    · subst x
      simp [wave,Complex.zero_cpow (ne_zero_of_re_pos p)]
      ring
    have nonzero : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr nz
    unfold wave
    rw [cpow_sub _ _ nonzero,cpow_one,add_sub_cancel_right]
    field_simp
  have plus : 0 < (s+1).re := by rw [add_re,one_re];linarith
  simp only [eq]
  rw [intervalIntegral.integral_add ((wave_integrable p a b).const_mul z)
    ((wave_integrable plus a b).const_mul w),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,wave_integral p,wave_integral plus]

def blend (s : ℂ) (N : ℕ) (x : ℝ) :=
  ∑ d ∈ Finset.Ioc 0 N, atom d * probe s d x

theorem blend_eq (s : ℂ) {N : ℕ} (large : 2 ≤ N) {x : ℝ} (low : 1/(N:ℝ) < x) (high : x ≤ 1) :
    blend s N x = wave s x * (if x ≤ 1/2 then -1+3*(x:ℂ) else 1-(x:ℂ)) := by
  rw [← average_sum large low high,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold probe
  ring

theorem blend_integrable {s : ℂ} (p : 0 < s.re) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (blend s N) volume a b := by
  rw [show blend s N = ∑ d ∈ Finset.Ioc 0 N, (fun x ↦ atom d * probe s d x) by
    funext x; simp [blend]]
  exact IntervalIntegrable.sum (s:=Finset.Ioc 0 N)
    (fun (d : ℕ) _ ↦ (probe_integrable p d a b).const_mul (atom d))

theorem evaluation {s : ℂ} (p : 0 < s.re) {N : ℕ} (large : 2 ≤ N) :
    let u := 1/(N:ℝ)
    s * (s+1) * (∫ x in u..1, blend s N x) =
      mainTerm s + (s+1 - 3*(u:ℂ)*s) * (u:ℂ)^s := by
  intro u
  have n : (2:ℝ) ≤ N := by exact_mod_cast large
  have up : 0 < u := by
    dsimp [u]
    have : 0 < (N:ℝ) := by linarith
    positivity
  have h : u ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) n
  have lo : (∫ x in u..(1/2:ℝ), blend s N x) =
      ∫ x in u..(1/2:ℝ), wave s x * (-1+3*(x:ℂ)) := by
    apply intervalIntegral.integral_congr_ae
    refine .of_forall fun x hx ↦ ?_
    rw [uIoc_of_le h] at hx
    rw [blend_eq s large hx.1 (by linarith [hx.2]),ite_eq_left hx.2]
  have hi : (∫ x in (1/2:ℝ)..1, blend s N x) =
      ∫ x in (1/2:ℝ)..1, wave s x * (1+(-1)*(x:ℂ)) := by
    apply intervalIntegral.integral_congr_ae
    refine .of_forall fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hx
    rw [blend_eq s large (h.trans_lt hx.1) hx.2,ite_eq_right (not_le.mpr hx.1)]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (blend_integrable p N u (1/2)) (blend_integrable p N _ 1),lo,hi,
    affine p,affine p,mainTerm, ofReal_one, one_cpow, one_cpow,
    cpow_add _ _ (ofReal_ne_zero.mpr up.ne'), cpow_one,
    cpow_add _ _ (ofReal_ne_zero.mpr (by norm_num : (1/2:ℝ) ≠ 0)),cpow_one]
  have nz := ne_zero_of_re_pos p
  have plus : s+1 ≠ 0 := ne_zero_of_re_pos (by rw [add_re,one_re];linarith)
  push_cast
  field_simp
  ring

open Finset MertensEnvelope

theorem remaining {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) (zero : riemannZeta s = 0)
    {N : ℕ} (large : 2 ≤ N) :
    let u := 1/(N:ℝ)
    (∫ x in u..1, blend s N x) = -(∑ d ∈ Finset.Ioc 0 N, (mertens d:ℂ) *
      (prim s d u - prim s (↑(d+1:ℕ)) u)) := by
  intro u
  have n : (2:ℝ) ≤ N := by exact_mod_cast large
  have hu : u ≤ 1 := (one_div_le_one_div_of_le (by norm_num) n).trans (by norm_num)
  have each (d : ℕ) (hd : 1 ≤ d) :
      (∫ x in u..1, probe s d x) = -prim s d u := by
    have vanish := zero_moment p off zero (Nat.one_le_cast.mpr hd)
    have join := intervalIntegral.integral_add_adjacent_intervals
      (probe_integrable p d 0 u) (probe_integrable p d u 1)
    change prim s d u + _ = prim s d 1 at join
    rw [vanish] at join
    linear_combination join
  have last : prim s ((N+1:ℕ):ℝ) u = 0 := by
    have eq := each (N+1) (by omega)
    have vanish : (∫ x in u..1, probe s ((N+1:ℕ):ℝ) x) = 0 := by
      have z : (∫ _x in u..1, (0:ℂ)) = 0 := by simp
      refine Eq.trans ?_ z
      apply intervalIntegral.integral_congr_ae
      refine .of_forall fun x hx ↦ ?_
      rw [uIoc_of_le hu] at hx
      have gt : 1 < ((N+1:ℕ):ℝ)*x := by
        rw [mul_comm,← div_lt_iff₀ (by positivity : 0 < ((N+1:ℕ):ℝ))]
        have np : 0 < (N:ℝ) := by linarith
        exact (one_div_le_one_div_of_le np (by simp : (N:ℝ) ≤ ↑(N+1:ℕ))).trans_lt hx.1
      simp only [probe,silent gt,mul_zero]
    rw [vanish] at eq
    exact neg_eq_zero.mp eq.symm
  have eq (d : ℕ) (mem : d ∈ Finset.Ioc 0 N) :
      (∫ x in u..1, atom d * probe s d x) = -(atom d * prim s d u) := by
    rw [intervalIntegral.integral_const_mul, each d (mem_Ioc.mp mem).1, mul_neg]
  unfold blend
  rw [intervalIntegral.integral_finsetSum (f:=fun (d : ℕ) x ↦ atom d * probe s d x)
    (fun d _ ↦ (probe_integrable p d u 1).const_mul _),
    sum_congr rfl eq,sum_neg_distrib,summation N (fun d ↦ prim s d u),last,mul_zero,add_zero]

def mean (N : ℕ) : ℝ := (∑ d ∈ Finset.Ioc 0 N, |(mertens d:ℝ)|) / N

theorem mean_nonneg (N : ℕ) : 0 ≤ mean N :=
  div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

theorem entire_estimate {s : ℂ} (p : 0 < s.re) (small : s.re < 1) (zero : riemannZeta s = 0)
    {N : ℕ} (large : 2 ≤ N) :
    let u := 1/(N:ℝ)
    ‖∫ x in u..1, blend s N x‖ ≤ (1 + ‖s‖) * u^s.re * mean N := by
  intro u
  have np : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have up : 0 < u := by dsimp [u];positivity
  have off : s ≠ 1 := by rintro rfl; simp at small
  have rest := remaining p off zero large
  simp only at rest
  rw [rest,norm_neg]
  apply (norm_sum_le ..).trans
  rw [mean,← mul_div_assoc,mul_sum,Finset.sum_div]
  apply sum_le_sum
  intro d hd
  have dp : (0:ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
  rw [norm_mul,norm_ratCast,Nat.cast_add_one]
  refine (mul_le_mul_of_nonneg_left (flat_difference p small.le dp up) (abs_nonneg _)).trans_eq ?_
  dsimp only [u]
  ring

theorem obstruction {s : ℂ} (p : 0 < s.re) (small : s.re < 1) (zero : riemannZeta s = 0)
    {N : ℕ} (large : 2 ≤ N) :
    ‖mainTerm s‖ * (N:ℝ)^s.re ≤ ‖s+1‖ + 3*‖s‖ +
      ‖s‖*‖s+1‖*(1+‖s‖)*mean N := by
  let u := 1/(N:ℝ)
  have n : (2:ℝ) ≤ N := by exact_mod_cast large
  have np : (0:ℝ) < N := by linarith
  have up : 0 < u := by dsimp [u]; positivity
  have le : u ≤ 1 := (one_div_le_one_div_of_le (by norm_num) n).trans (by norm_num)
  let I := ∫ x in u..1, blend s N x
  have id : mainTerm s = s*(s+1)*I - (s+1 - 3*(u:ℂ)*s)*(u:ℂ)^s :=
    eq_sub_of_add_eq (evaluation p large).symm
  have base := norm_sub_le (s*(s+1)*I) ((s+1 - 3*(u:ℂ)*s)*(u:ℂ)^s)
  rw [← id,norm_mul,norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos up] at base
  have fixed : ‖s+1 - 3*(u:ℂ)*s‖ ≤ ‖s+1‖ + 3*‖s‖ := by
    apply (norm_sub_le ..).trans
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg up.le]
    linarith only [mul_le_mul_of_nonneg_right le (norm_nonneg s)]
  have size : ‖I‖ ≤ (1+‖s‖)*u^s.re*mean N := entire_estimate p small zero large
  have final := base.trans (add_le_add (mul_le_mul_of_nonneg_left size (by positivity))
    (mul_le_mul_of_nonneg_right fixed (by positivity)))
  rw [show u^s.re = ((N:ℝ)^s.re)⁻¹ by
    rw [show u = (N:ℝ)⁻¹ by simp [u],Real.inv_rpow np.le]] at final
  apply (le_div_iff₀ (Real.rpow_pos_of_pos np _)).mp
  exact final.trans_eq (by ring)

end CleanPeaches.Smoothed
