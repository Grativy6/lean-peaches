import clients.MeanTest

/-! Move the reference level of the Mertens walk to any real c.
The same c is used at the endpoint and its half, then eliminated. -/
noncomputable section
namespace CleanPeaches.Deviation
open Pulse Smoothed MeasureTheory Complex Finset Filter MertensEnvelope

def amount (N : ℕ) (c : ℝ) := ∑ d ∈ Ioc 0 N, |(mertens d:ℝ) - c|
def dev (N : ℕ) (c : ℝ) := amount N c / N

def weighted (s : ℂ) (N : ℕ) (c : ℝ) :=
  let u := 1/(N:ℝ)
  ∑ d ∈ Ioc 0 N, ((mertens d:ℂ) - (c:ℂ)) *
     (prim s d u - prim s (↑(d+1:ℕ)) u)

theorem amount_mono {a b : ℕ} (le : a ≤ b) (c : ℝ) : amount a c ≤ amount b c :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ h ↦ mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans le⟩)
    (fun _ _ _ ↦ abs_nonneg _)

theorem dev_nonneg (N : ℕ) (c : ℝ) : 0 ≤ dev N c :=
  div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

theorem center_price {N : ℕ} (pos : 0 < N) (c : ℝ) :
    |c| * (1/(N:ℝ)) ≤ 1 + dev N c := by
  have first : |1-c| ≤ amount N c := by
    have h := amount_mono (show 1 ≤ N from pos) c
    simpa [amount,mertens] using h
  have bias : |c| ≤ 1 + |1-c| := by
    have z := abs_sub_le c 1 0
    rw [abs_sub_comm c 1] at z
    simpa [add_comm] using z
  have one : (1:ℝ) ≤ N := by exact_mod_cast pos
  unfold dev
  rw [mul_one_div,div_le_iff₀ (by positivity : (0:ℝ) < N),add_mul,
    div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  linarith only [bias,first,one]

theorem weighted_le {s : ℂ} (p : 0 < s.re) (small : s.re ≤ 1)
    {N : ℕ} (pos : 0 < N) (c : ℝ) :
    ‖weighted s N c‖ ≤ (1 + ‖s‖) * (1/(N:ℝ))^s.re * dev N c := by
  unfold weighted
  dsimp only
  apply (norm_sum_le ..).trans
  rw [dev,amount,← mul_div_assoc,mul_sum,Finset.sum_div]
  apply sum_le_sum
  intro d hd
  have dp : (0:ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
  have eq : (mertens d:ℂ) - (c:ℂ) = (((mertens d:ℝ) - c:ℝ):ℂ) := by push_cast; rfl
  rw [norm_mul,eq,norm_real,Real.norm_eq_abs,Nat.cast_add_one]
  exact (mul_le_mul_of_nonneg_left
    (flat_difference p small dp (by positivity : (0:ℝ)<1/N)) (abs_nonneg _)).trans_eq (by ring)

theorem boundary_zero {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) (zero : riemannZeta s = 0)
    {N : ℕ} (large : 2 ≤ N) : prim s (↑(N+1:ℕ)) (1/(N:ℝ)) = 0 := by
  let u := 1/(N:ℝ)
  let d : ℝ := ↑(N+1:ℕ)
  have np : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have le : u ≤ 1 := by rw [show u = 1/(N:ℝ) from rfl,div_le_one np];exact Nat.one_le_cast.mpr (by omega)
  have h := zero_moment p off zero (show 1 ≤ d by dsimp [d];simp)
  have z : (∫ x in u..1, probe s d x) = 0 := by
    refine Eq.trans ?_ (show (∫ _ in u..1, (0:ℂ)) = 0 by simp)
    apply intervalIntegral.integral_congr_ae
    refine .of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le le] at hx
    have big : 1 < d*x := by
      rw [mul_comm,← div_lt_iff₀ (by dsimp [d];positivity : 0 < d)]
      exact (one_div_le_one_div_of_le np (show (N:ℝ) ≤ d by dsimp [d];simp)).trans_lt hx.1
    simp only [probe,silent big,mul_zero]
  have join := intervalIntegral.integral_add_adjacent_intervals
    (probe_integrable p d 0 u) (probe_integrable p d u 1)
  change prim s d u + _ = prim s d 1 at join
  rwa [h,z,add_zero] at join

theorem centered_sum {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) (zero : riemannZeta s = 0)
    {N : ℕ} (large : 2 ≤ N) (c : ℝ) :
    let u := 1/(N:ℝ)
    (∫ x in u..1, blend s N x) = -(weighted s N c + c * prim s 1 u) := by
  intro u
  let f (d : ℕ) := prim s d u
  have tel (n : ℕ) : ∑ d ∈ Ioc 0 n, (f d - f (d+1)) = f 1 - f (n+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Ioc_succ_top (Nat.zero_le _),ih];ring
  have last : f (N+1) = 0 := boundary_zero p off zero large
  have exactSum : ∑ d ∈ Ioc 0 N, (f d - f (d+1)) = prim s 1 u := by
    rw [tel,last,sub_zero]
    simp [f]
  have h := remaining p off zero large
  change (∫ x in u..1, blend s N x) = -(∑ d ∈ Ioc 0 N, (mertens d:ℂ)*(f d-f (d+1))) at h
  rw [h]
  unfold weighted
  change _ = -((∑ d ∈ Ioc 0 N, ((mertens d:ℂ) - (c:ℂ))*(f d-f (d+1))) + _)
  simp only [sub_mul,sum_sub_distrib,← mul_sum,exactSum,sub_add_cancel]

def shift (s : ℂ) (c : ℝ) := (s+1)*(c:ℂ)/2
def bias (s : ℂ) := ‖s+1‖ + 3*‖s‖ + ‖s‖*‖s+1‖
def factor (s : ℂ) := ‖s‖*‖s+1‖*(2+‖s‖)

theorem shifted {s : ℂ} (p : 0 < s.re) (small : s.re < 1) (zero : riemannZeta s = 0)
    {N : ℕ} (large : 2 ≤ N) (c : ℝ) :
    let u := 1/(N:ℝ)
    mainTerm s + shift s c * (u:ℂ)^s =
      -(s*(s+1) * (weighted s N c + c * residual s 1 u)) -
        (s+1-3*(u:ℂ)*s) * (u:ℂ)^s := by
  intro u
  have off : s ≠ 1 := by rintro rfl; simp at small
  have h := evaluation p large
  have h' := centered_sum p off zero large c
  dsimp only at h h'
  rw [h'] at h
  have primitive : prim s 1 u = residual s 1 u + (u:ℂ)^s/s*(1/2) := by
    rw [residual_eq p, wave_integral p,ofReal_zero,zero_cpow (ne_zero_of_re_pos p),
      sub_zero,sub_add_cancel]
  change s * (s+1) * -(weighted s N c + c * prim s 1 u) =
      mainTerm s + (s+1 - 3*(u:ℂ)*s) * (u:ℂ)^s at h
  rw [primitive] at h
  unfold shift
  have nz := ne_zero_of_re_pos p
  linear_combination (norm := field_simp) -h
  ring

theorem band {s : ℂ} (p : 0 < s.re) (small : s.re < 1) (zero : riemannZeta s = 0)
    {N : ℕ} (large : 2 ≤ N) (c : ℝ) :
    |‖mainTerm s‖ * (N:ℝ)^s.re - ‖shift s c‖| ≤ bias s + factor s * dev N c := by
  let u := 1/(N:ℝ)
  have np : 0 < N := by omega
  have pos : (0:ℝ) < N := by positivity
  have up : 0 < u := by dsimp [u]; positivity
  have one : u ≤ 1 := (div_le_one pos).mpr (Nat.one_le_cast.mpr np)
  have cap : ‖residual s 1 u‖ ≤ u^s.re * u := by
    simpa only [Smoothed.residual,one_mul,sub_zero] using patch p zero_lt_one (le_refl 0) up.le
  have ccap : ‖(c:ℂ) * residual s 1 u‖ ≤ u^s.re * (1 + dev N c) := by
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left cap (abs_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (center_price np c) (by positivity)
  have corr : ‖s+1 - 3*(u:ℂ)*s‖ ≤ ‖s+1‖ + 3*‖s‖ := by
    apply (norm_sub_le ..).trans
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg up.le]
    linarith only [mul_le_mul_of_nonneg_right one (norm_nonneg s)]
  have h := abs_norm_sub_norm_le (mainTerm s) (-(shift s c * (u:ℂ)^s))
  have identity := shifted p small zero large c
  dsimp only at identity
  rw [sub_neg_eq_add, norm_neg,norm_mul,norm_cpow_eq_rpow_re_of_pos up, identity] at h
  have top := h.trans (norm_sub_le ..)
  rw [norm_neg,norm_mul,norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos up] at top
  have charge := (norm_add_le ..).trans (add_le_add (weighted_le p small.le np c) ccap)
  have total := top.trans (add_le_add
    (mul_le_mul_of_nonneg_left charge (by positivity))
    (mul_le_mul_of_nonneg_right corr (by positivity)))
  have fee : |‖mainTerm s‖ - ‖shift s c‖ * u^s.re| ≤
      (bias s + factor s * dev N c) * u^s.re := by
    apply total.trans_eq
    unfold bias factor
    dsimp only [u]
    ring
  rw [show u^s.re = ((N:ℝ)^s.re)⁻¹ by
        rw [show u = (N:ℝ)⁻¹ by simp [u],Real.inv_rpow pos.le],
      ← div_eq_mul_inv,← div_eq_mul_inv] at fee
  have npow := Real.rpow_pos_of_pos pos s.re
  rw [← mul_div_cancel_right₀ ‖mainTerm s‖ npow.ne',← sub_div,abs_div,abs_of_pos npow] at fee
  exact (div_le_div_iff_of_pos_right npow).mp fee

theorem half_fee {N : ℕ} (large : 4 ≤ N) (c : ℝ) : dev (N/2) c ≤ 3 * dev N c := by
  have p : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have p' : (0:ℝ) < ((N/2:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < N/2)
  have size : (N:ℝ) ≤ 3*((N/2:ℕ):ℝ) := by exact_mod_cast (by omega : N ≤ 3*(N/2))
  have nn : 0 ≤ amount N c := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold dev
  rw [← mul_div_assoc,div_le_div_iff₀ p' p]
  exact (mul_le_mul_of_nonneg_right (amount_mono (Nat.div_le_self N 2) c) p.le).trans
    ((mul_le_mul_of_nonneg_left size nn).trans_eq (by ring))

def leading (s : ℂ) := ‖mainTerm s‖ * (1 - (1/2:ℝ)^s.re)

theorem leading_pos {s : ℂ} (p : 0 < s.re) (small : s.re < 1) : 0 < leading s :=
  mul_pos (norm_pos_iff.mpr (main_ne small))
    (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) p))

/-- The two magnitudes share the same translation. Subtract their bounds
to remove it. This works for every real center, including the median. -/
theorem obstruction {s : ℂ} (p : 0 < s.re) (small : s.re < 1) (zero : riemannZeta s = 0)
    {N : ℕ} (large : 4 ≤ N) (c : ℝ) :
    leading s * (N:ℝ)^s.re ≤ 2 * bias s + 4 * factor s * dev N c := by
  have full := (abs_le.mp (band p small zero (by omega : 2 ≤ N) c)).2
  have half := (abs_le.mp (band p small zero (by omega : 2 ≤ N/2) c)).1
  have shift_le : ((N/2:ℕ):ℝ) ≤ (1/2:ℝ)*N := by
    simpa [div_eq_mul_inv,mul_comm] using (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=2))
  have control := Real.rpow_le_rpow (by positivity) shift_le p.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by positivity)] at control
  have fp : 0 ≤ factor s := by unfold factor; positivity
  unfold leading
  linarith only [full,half,mul_le_mul_of_nonneg_left control (norm_nonneg (mainTerm s)),
    mul_le_mul_of_nonneg_left (half_fee large c) fp]

def AtPower (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, ∃ N ≥ K, ∃ c : ℝ, dev N c ≤ C * (N:ℝ)^β

theorem nonvanishing {β : ℝ} (b : 0 ≤ β) (cheap : AtPower β)
    {s : ℂ} (right : β < s.re) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with high|small
  · exact riemannZeta_ne_zero_of_one_le_re high
  intro zero
  have p := lt_of_le_of_lt b right
  obtain ⟨C,nn,avail⟩ := cheap
  have ap := leading_pos p small
  have bp : 0 ≤ 2*bias s := by unfold bias; positivity
  have dp : 0 ≤ 4*factor s := by unfold factor; positivity
  have grow := (tendsto_rpow_atTop (sub_pos.mpr right)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,late⟩ := eventually_atTop.mp
    (grow.eventually_gt_atTop ((2*bias s + 4*factor s*C)/leading s))
  obtain ⟨N,large,c,paid⟩ := avail (max K 4)
  have hn : 4 ≤ N := (le_max_right ..).trans large
  have gt : (2*bias s + 4*factor s*C)/leading s < (N:ℝ)^(s.re-β) :=
    late N ((le_max_left ..).trans large)
  have x : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr (by omega)
  have xp := zero_lt_one.trans_le x
  have top := mul_lt_mul_of_pos_right ((div_lt_iff₀ ap).mp gt) (Real.rpow_pos_of_pos xp β)
  rw [mul_right_comm _ (leading s),← Real.rpow_add xp,sub_add_cancel] at top
  have denom := mul_le_mul_of_nonneg_left (Real.one_le_rpow x b) bp
  linarith only [top,obstruction p small zero hn c,mul_le_mul_of_nonneg_left paid dp,denom]

theorem rh_of_deviation (h : ∀ β : ℝ, 1/2 < β → AtPower β) : _root_.RiemannHypothesis := by
  apply rh_of_right
  intro s hs _
  obtain ⟨β,b,hi⟩ := exists_between hs
  exact nonvanishing (by linarith) (h β b) hi

end CleanPeaches.Deviation
