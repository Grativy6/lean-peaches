import clients.MeanTest
import clients.Tent

/-! Möbius inversion on all the quotient addresses at once. This is
the arithmetic transfer inspired by the one-sided PAL prime-area test. -/
noncomputable section
namespace CleanPeaches.Tent
open Finset MertensEnvelope MeasureTheory

def M (t : ℝ) := (mertens ⌊t⌋₊:ℝ)

theorem zero_below {t : ℝ} (h : t < 1) : M t = 0 := by
  simp [M,Nat.floor_eq_zero.mpr h,mertens]

theorem integer_bound {N k : ℕ} (short : k ≤ N) :
    |(∑ j ∈ Ioc 0 N, sign j * (mertens (k/j):ℝ))| ≤ 1 := by
  let f (d : ℕ) := (ArithmeticFunction.moebius d:ℝ)
  have entry (j : ℕ) (hj : j ∈ Ioc 0 N) :
      sign j * (mertens (k/j):ℝ) =
        ∑ d ∈ Ioc 0 N, if j*d ≤ k then sign j * f d else 0 := by
    have jp := (mem_Ioc.mp hj).1
    have labels : (Ioc 0 N).filter (fun d ↦ j*d ≤ k) = Ioc 0 (k/j) := by
      have hle := (Nat.div_le_self k j).trans short
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mul_comm j d,← Nat.le_div_iff_mul_le jp]
      omega
    rw [← sum_filter,labels,← mul_sum]
    simp [f,mertens]
  have dual (d : ℕ) (hd : d ∈ Ioc 0 N) :
      (∑ j ∈ Ioc 0 N, if j*d ≤ k then sign j * f d else 0) =
        ((OddQuotients.mu d * OddQuotients.oddBit d k:ℚ):ℝ) := by
    have dp := (mem_Ioc.mp hd).1
    have labels : (Ioc 0 N).filter (fun j ↦ j*d ≤ k) = Ioc 0 (k/d) := by
      have hle := (Nat.div_le_self k d).trans short
      ext j
      simp only [mem_filter,mem_Ioc,← Nat.le_div_iff_mul_le dp]
      omega
    rw [← sum_filter,labels,← sum_mul,sum_sign]
    simp [OddQuotients.mu,OddQuotients.oddBit,f,mul_comm]
  rw [sum_congr rfl entry,sum_comm,sum_congr rfl dual,← Rat.cast_sum]
  rcases Nat.eq_zero_or_pos k with h|p
  · simp [h,OddQuotients.oddBit]
  · rw [Pulse.inversion p short]
    split <;> norm_num

theorem real_bound {N : ℕ} {x : ℝ} (small : x ≤ N) :
    |(∑ j ∈ Ioc 0 N, sign j * M (x/j))| ≤ 1 := by
  have hk : ⌊x⌋₊ ≤ N := (Nat.floor_mono small).trans_eq (Nat.floor_natCast N)
  simpa only [M,Nat.floor_div_natCast] using integer_bound hk

theorem measurable_M : Measurable M :=
  (measurable_of_countable (fun n ↦ (mertens n:ℝ))).comp Nat.measurable_floor

theorem M_le {x : ℝ} (hx : 0 ≤ x) : |M x| ≤ x := by
  unfold M mertens
  rw [Rat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have term (i : ℕ) : |(((ArithmeticFunction.moebius i:ℚ):ℝ))| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=i))
  apply (sum_le_sum (fun i _ ↦ term i)).trans
  simpa using Nat.floor_le hx

theorem int_scaled {d : ℝ} (p : 0 < d) {a b : ℝ} (ha : 0 ≤ a) (le : a ≤ b) :
    IntervalIntegrable (fun x ↦ M (x/d)) volume a b := by
  apply (intervalIntegrable_const (c:=b/d)).mono_fun'
  · exact (measurable_M.comp (by fun_prop : Measurable (fun x ↦ x/d))).aestronglyMeasurable
  · rw [Set.uIoc_of_le le]
    filter_upwards [ae_restrict_mem (μ:=volume)
      (measurableSet_Ioc (a:=a) (b:=b))] with x hx
    rw [Real.norm_eq_abs]
    exact (M_le (div_nonneg (ha.trans hx.1.le) p.le)).trans (div_le_div_of_nonneg_right hx.2 p.le)

theorem int_M {a b : ℝ} (ha : 0 ≤ a) (le : a ≤ b) : IntervalIntegrable M volume a b := by
  simpa only [div_one] using int_scaled zero_lt_one ha le

theorem continuous_ramp (T : ℝ) : Continuous (ramp T) := by unfold ramp; fun_prop

theorem continuous_alt (N : ℕ) (T : ℝ) : Continuous (alt N T) := by
  unfold alt ramp
  fun_prop

theorem continuous_paired (N : ℕ) : Continuous (paired N) := by
  have a := continuous_alt N N
  have b := continuous_alt N ((N:ℝ)/2)
  exact a.fun_add (continuous_const.fun_mul b)

theorem exchange {d N T : ℝ} (hn : 0 ≤ N) (hd : 1 ≤ d) (cap : T ≤ N) :
    (∫ x in (0:ℝ)..N, d * ramp T (d*x) * M x) =
      ∫ x in (0:ℝ)..N, ramp T x * M (x/d) := by
  let f (x : ℝ) := ramp T x * M (x/d)
  have dp := zero_lt_one.trans_le hd
  have hi := le_mul_of_one_le_left hn hd
  have last : (∫ x in N..d*N, f x) = 0 := by
    refine Eq.trans ?_ (show (∫ _ in N..d*N, (0:ℝ)) = 0 by simp)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hi] at hx
    have far := cap.trans hx.1
    simp [f,ramp,max_eq_right (sub_nonpos.mpr far)]
  have join := intervalIntegral.integral_add_adjacent_intervals
    ((int_scaled dp le_rfl hn).continuousOn_mul (continuous_ramp T).continuousOn)
    ((int_scaled dp hn hi).continuousOn_mul (continuous_ramp T).continuousOn)
  change (∫ x in (0:ℝ)..N, f x) + (∫ x in N..d*N, f x) = ∫ x in (0:ℝ)..d*N, f x at join
  rw [last,add_zero] at join
  have scale := intervalIntegral.integral_comp_mul_left (a:=0) (b:=N) f dp.ne'
  rw [mul_zero, ← join,smul_eq_mul] at scale
  calc
    _ = ∫ x in (0:ℝ)..N, d * f (d*x) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [f,mul_div_cancel_left₀ _ dp.ne',mul_assoc]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,scale,mul_inv_cancel_left₀ dp.ne']

theorem alternating_bound {N : ℕ} {T : ℝ} (pos : 0 ≤ T) (cap : T ≤ N) :
    |∫ x in (0:ℝ)..(N:ℝ), alt N T x * M x| ≤ T*N := by
  have nn := Nat.cast_nonneg (α:=ℝ) N
  let l (d : ℕ) (x : ℝ) := sign d * ((d:ℝ) * ramp T (d*x)) * M x
  let r (d : ℕ) (x : ℝ) := sign d * (ramp T x * M (x/d))
  have il (d : ℕ) (_ : d ∈ Ioc 0 N) : IntervalIntegrable (l d) volume 0 N :=
    (int_M le_rfl nn).continuousOn_mul
      (show Continuous (fun x ↦ sign d * ((d:ℝ) * ramp T (d*x))) by unfold ramp;fun_prop).continuousOn
  have ir (d : ℕ) (hd : d ∈ Ioc 0 N) : IntervalIntegrable (r d) volume 0 N := by
    have dp : (0:ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    exact ((int_scaled dp le_rfl nn).continuousOn_mul (continuous_ramp T).continuousOn).const_mul _
  have eq (d : ℕ) (hd : d ∈ Ioc 0 N) :
      (∫ x in (0:ℝ)..(N:ℝ), l d x) = ∫ x in (0:ℝ)..(N:ℝ), r d x := by
    have ge : (1:ℝ) ≤ d := Nat.one_le_cast.mpr (mem_Ioc.mp hd).1
    simp only [l,r,mul_assoc (sign d),intervalIntegral.integral_const_mul,exchange nn ge cap]
  have rewrite (x : ℝ) : alt N T x * M x = ∑ d ∈ Ioc 0 N, l d x := by
    simp only [alt,l,sum_mul]
  simp only [rewrite]
  rw [intervalIntegral.integral_finsetSum il,sum_congr rfl eq,
    ← intervalIntegral.integral_finsetSum ir]
  have lim : ‖∫ x in (0:ℝ)..(N:ℝ), ∑ d ∈ Ioc 0 N, r d x‖ ≤ T * |(N:ℝ)-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le nn] at hx
    have factor : (∑ d ∈ Ioc 0 N, r d x) = ramp T x * ∑ d ∈ Ioc 0 N, sign d * M (x/d) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      unfold r
      ring
    rw [factor,Real.norm_eq_abs,abs_mul,ramp,abs_of_nonneg (le_max_right _ _)]
    exact (mul_le_of_le_one_right (le_max_right _ _) (real_bound hx.2)).trans
      (max_le (sub_le_self _ hx.1.le) pos)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg nn] using lim

theorem paired_charge (N : ℕ) :
    |∫ x in (0:ℝ)..(N:ℝ), paired N x * M x| ≤ 3*(N:ℝ)^2 := by
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have help (T : ℝ) := (int_M le_rfl nn).continuousOn_mul (continuous_alt N T).continuousOn
  simp only [paired,add_mul,mul_assoc (4:ℝ)]
  rw [intervalIntegral.integral_add (help _) ((help _).const_mul _),
      intervalIntegral.integral_const_mul]
  have a := alternating_bound (N:=N) nn le_rfl
  have b := alternating_bound (N:=N) (by positivity : (0:ℝ) ≤ N/2) (half_le_self nn)
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [a,b]

end CleanPeaches.Tent
