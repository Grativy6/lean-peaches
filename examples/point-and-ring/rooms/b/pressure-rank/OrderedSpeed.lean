import PressureBand

/-! A second route for monotone angular speed. No count of widths is
needed, only the comparison of values at the observation time. -/
noncomputable section
namespace RingLab.FiniteWidth
open Real Set MeasureTheory RingLab.Mixture RingLab.Gauge RingLab.Band
variable {q : ℝ}

private theorem comparison (hq : 0 ≤ q) :
    √q * classic 3 (q/2) ≤ 1.5*Band.crest := by
  have p := crest_pos
  apply le_of_sq_le_sq _ (by positivity)
  have eq : (√q * classic 3 (q/2))^2 = 2*Mixture.speed (classic 3) (q/2) := by
    rw [mul_pow,sq_sqrt hq,Mixture.speed];ring
  have h : Mixture.speed (classic 3) (q/2) ≤ Band.crest^2 := by
    rw [Band.crest, squared _ (by norm_num),at_three]
    exact reference_peak _ (by positivity)
  rw [eq];nlinarith

private theorem variation (hq : 0≤q) :
    √q * classic 3 (31*q/32) * (q/256) ≤ 0.04*Band.crest := by
  have q0 : 0≤classic 3 (q/2) := by rw [at_three,ω];positivity
  have e : classic 3 (31*q/32) = classic 3 (q/2) * exp (-(15*q/256)) := by
    rw [at_three,ω,ω,mul_assoc,←exp_add]
    congr 2
    ring
  have slope : exp (-(15*q/256)) * (q/256) ≤ 2/75 := by
    have bound : (15*q/256)*exp (-(15*q/256)) ≤ 1/exp 1 := by
      have k := mul_le_mul_of_nonneg_right
        (add_one_le_exp (15*q/256 - 1)) (exp_pos (-(15*q/256))).le
      rw [←exp_add,show 15*q/256-1+ -(15*q/256) = -1 by ring,exp_neg 1,← one_div] at k
      linarith
    have u : 1/exp 1 ≤ 2/5 := (div_le_iff₀ (exp_pos _)).mpr (by linarith [exp_one_gt_d9])
    linarith
  rw [e,←mul_assoc, mul_assoc (√q * _)]
  apply le_trans (mul_le_mul (comparison hq) slope (by positivity)
    (by have := crest_pos; positivity))
  exact le_of_eq (by ring)

private theorem fall {x y : ℝ} (hx : 31*q/32≤x) (h : y-x≤q/32) (hq : 0 ≤ q) :
    √q*classic 3 x - √q*classic 3 y ≤ 0.04*Band.crest := by
  have e : classic 3 y = classic 3 x * exp ((x-y)/8) := by
    rw [at_three,ω,ω,mul_assoc,←exp_add]
    congr 2
    ring
  have c : classic 3 x ≤ classic 3 (31*q/32) := by
    rw [at_three,ω,ω]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  have p : 0 ≤ classic 3 x := by rw [at_three,ω]; positivity
  have d : 1-exp ((x-y)/8) ≤ q/256 := by linarith [add_one_le_exp ((x-y)/8)]
  rw [e,←mul_assoc]
  have k := mul_le_mul_of_nonneg_left d (mul_nonneg (sqrt_nonneg q) p)
  have l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (sqrt_nonneg q))
    (by positivity : (0:ℝ)≤q/256)
  linarith only [k,l,variation hq]

theorem contract_flow {G : Flow} (f : Realized G) :
    well G 3 ≤ well G 1 := by
  obtain ⟨ι,fi,c,a,h,rfl⟩ := f
  exact contract c a h (by norm_num) (by norm_num)

private theorem nearby {G : Flow} (f : Realized G) (size : well G 1 ≤ 3/256000000)
    (hq : 0 < q) {l : ℝ} (hl : 0 ≤ l) :
    ∃ t ∈ Ioc l (l+q/32), |√q*G 3 t| < 0.05*Band.crest := by
  have tail : Ioc l (l+q/32) ⊆ Ioi (0:ℝ) := fun _ h => hl.trans_lt h.1
  have p := crest_pos
  by_contra! bad
  have all := Gauge.finite (by norm_num : (0:ℝ)≤3) f f
  have claim (x : ℝ) (hx : x ∈ Ioc l (l+q/32)) :
      (0.05*Band.crest)^2 ≤ q * (G 3 x*G 3 x) := by
    have h := pow_le_pow_left₀ (by positivity) (bad x hx) 2
    rw [sq_abs,mul_pow (√q),sq_sqrt hq.le,sq (G 3 x)] at h
    exact h
  have i := setIntegral_mono_on (integrableOn_const (by simp))
    ((all.mono_set tail).const_mul q) measurableSet_Ioc claim
  rw [setIntegral_const,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left (by positivity),
      smul_eq_mul,integral_const_mul] at i
  have b := setIntegral_mono_set (s:=Ioc l (l+q/32)) all (Filter.Eventually.of_forall fun _ => mul_self_nonneg _)
    (Filter.Eventually.of_forall fun x => @tail x)
  have small := (contract_flow f).trans size
  unfold well innerP at small
  have d : q * ((0.05*Band.crest)^2/32) ≤ q * (6/256000000) := by
    have e := mul_le_mul_of_nonneg_left b hq.le
    have j := mul_le_mul_of_nonneg_left small hq.le
    linarith only [e,j,i]
  have low := (mul_le_mul_iff_right₀ hq).mp d
  rw [mul_pow,crest_value] at low
  field_simp at low
  linarith only [low,exp_one_lt_d9]

theorem monotone_error (F : World) (dec : AntitoneOn (F.val 3) (Ici 0))
    (size : well (classic + (-1:ℝ) • F.val) 1 ≤ 3/256000000)
    (hq : 0 ≤ q) : |amp F.val q - amp classic q| < 0.09*Band.crest := by
  have p := crest_pos
  rcases hq.eq_or_lt with rfl|h
  · simp [amp]; positivity
  have f := plus realized_classic (times (-1) F.property)
  obtain ⟨x,hx,v⟩ := nearby f size h (l:=31*q/32) (by positivity)
  obtain ⟨y,hy,w⟩ := nearby f size h (l:=q) h.le
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul] at v w
  have xa : x ∈ Ici (0:ℝ) := by change 0 ≤ x;linarith [hx.1]
  have ya : y ∈ Ici (0:ℝ) := h.le.trans hy.1.le
  have a := mul_le_mul_of_nonneg_left (dec xa h.le (by linarith [hx.2])) (sqrt_nonneg q)
  have b := mul_le_mul_of_nonneg_left (dec h.le ya hy.1.le) (sqrt_nonneg q)
  rw [amp,amp,abs_lt]
  have c := fall (x:=x) (y:=q) hx.1.le (by linarith [hx.1]) h.le
  have d := fall (x:=q) (y:=y) (by linarith) (by linarith [hy.2]) h.le
  constructor <;> linarith only [abs_lt.mp v,abs_lt.mp w,a,b,c,d]

theorem monotone_band (F : World) (dec : AntitoneOn (F.val 3) (Ici 0))
    (pressure : reading 1 F ≤ 1.000001/256)
    (turn : 0.999999/16 ≤ record 1 3 F) : Located F := by
  apply FiniteWidth.locate
  have z : well (classic + (-1:ℝ) • F.val) 1 ≤ 3/256000000 := by
    rw [receipt (by norm_num) F,(standard (by norm_num : (0:ℝ)≤1)).1,
        show Axis.matchTime 1=3 by norm_num [Axis.matchTime],widthAt]
    linarith
  exact fun _ hq => monotone_error F dec z hq


theorem nonnegative_family {ι : Type} [Fintype ι] (c a : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, 0 < a i) :
    AntitoneOn (g c a (1/2) 3) (Ici 0) := by
  intro x _ y _ xy
  apply Finset.sum_le_sum
  intro i _
  have pw := positive (ha i) (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤3)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (hc i) (sq_nonneg _))
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg xy) pw.le)

#print axioms nonnegative_family

#print axioms monotone_error
#print axioms monotone_band
end RingLab.FiniteWidth
