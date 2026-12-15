import FlowSmoothing
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Compare the signed reference speed on a band to its peak.
We work in squared radius, so radius 1 to 3 means 1 < q < 9. -/
noncomputable section
namespace RingLab.Band
open Real Mixture Set
variable {q : ℝ}

def amp (F : Flow) (q : ℝ) := √q * F 3 q
def crest := amp classic 4

theorem squared (F : Flow) (hq : 0≤q) : amp F q ^ 2 = Mixture.speed (F 3) q := by
  rw [amp,mul_pow,sq_sqrt hq,Mixture.speed]

theorem crest_pos : 0 < crest := by
  rw [crest,amp,at_three,ω]
  positivity

theorem crest_value : crest^2 = 1/(1024*exp 1) := by
  rw [crest,squared _ (by norm_num), Mixture.speed,at_three,square]
  norm_num
  rw [exp_neg]
  ring

theorem price_ratio (q : ℝ) :
    Mixture.speed (classic 3) q = crest^2 * (q/4*exp (1-q/4)) := by
  rw [crest_value,Mixture.speed,at_three,square,exp_sub]
  rw [show -(2*q/8)= -(q/4) by ring,exp_neg]
  field_simp
  ring

theorem rise (a : ℝ) (ha : 0<a) (comp : q/a ≤ 1+(q-a)/4) :
    q/4*exp (1-q/4) ≤ a/4*exp (1-a/4) := by
  have b : q/a ≤ exp ((q-a)/4) := comp.trans (by linarith [add_one_le_exp ((q-a)/4)])
  have c := (div_le_iff₀ ha).mp b
  calc
    _ ≤ exp ((q-a)/4)*a/4*exp (1-q/4) := by gcongr
    _ = _ := by
      rw [show (1-a/4)=(q-a)/4+(1-q/4) by ring,exp_add]
      ring

theorem edge1 : (1:ℝ)/4*exp (1-1/4)<0.82^2 := by
  have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤3/8)
    (by norm_num)
  have b := pow_le_pow_left₀ (exp_pos _).le h 2
  rw [show (1:ℝ)-1/4=3/8+3/8 by norm_num, exp_add,←sq]
  linarith

theorem edge9 : (9:ℝ)/4*exp (1-9/4)<0.82^2 := by
  have h : 2.7 < exp 1 := by linarith [exp_one_gt_d9]
  have d : 1.25≤exp (1/4) := by linarith [add_one_le_exp (1/4)]
  have e : 3.375 < exp (1+1/4) := by
    rw [exp_add]
    nlinarith
  rw [show (1:ℝ)-9/4= -(1+1/4) by norm_num,exp_neg,← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _)]
  linarith

theorem outside (hq : 0≤q) (out : q≤1 ∨ 9≤q) :
    |amp classic q|<0.82*crest := by
  have p := crest_pos
  apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,squared classic hq,price_ratio,mul_pow,mul_comm ((0.82:ℝ)^2)]
  apply mul_lt_mul_of_pos_left _ (pow_pos p 2)
  rcases out with l|r
  · exact lt_of_le_of_lt (rise 1 one_pos (by linarith)) edge1
  exact lt_of_le_of_lt (rise 9 (by norm_num) (by linarith)) edge9

/-- D is the energy of the difference field at time 1. -/
def D (F : World) := energyAt (F.val + (-1:ℝ) • classic) 1

theorem uniform (F : World) (low : D F ≤ π/32000) (hq : 0≤q) :
    |amp F.val q - amp classic q| < 0.09*crest := by
  have p := crest_pos
  have bound := smoothing (plus F.property (times (-1) realized_classic)) (by norm_num : (0:ℝ)≤1)
    (by norm_num : (1:ℝ)<3) hq
  have e : amp F.val q-amp classic q=amp (F.val+(-1:ℝ) • classic) q := by
    simp only [amp,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  rw [e,←sq_lt_sq₀ (abs_nonneg _) (by positivity),sq_abs,squared _ hq,mul_pow,crest_value]
  have cmp : (π/32000)/(2*π*exp 1*(3-1)) < 0.09^2 * (1/(1024*exp 1)) := by
    field_simp
    norm_num
  exact lt_of_le_of_lt (bound.trans (div_le_div_of_nonneg_right low (by positivity))) cmp

def InBand (F : World) := ∀ q ≥ (0:ℝ),
    (∀ z ≥ (0:ℝ), Mixture.speed (F.val 3) z ≤ Mixture.speed (F.val 3) q) →
      1<q ∧ q<9

theorem closer (F : World) (low : D F ≤ π/32000) (hq : 0≤q) (out : q≤1 ∨ 9≤q) :
    Mixture.speed (F.val 3) q < Mixture.speed (F.val 3) 4 := by
  have b := abs_lt.mp (uniform F low hq)
  have c := abs_lt.mp (uniform F low (by norm_num : (0:ℝ)≤4))
  have m := abs_lt.mp (outside hq out)
  have p := crest_pos
  change -(0.09*crest) < amp F.val 4 - crest ∧ amp F.val 4 - crest < 0.09*crest at c
  have cmp : |amp F.val q| < amp F.val 4 := by
    rw [abs_lt];constructor <;> linarith
  rw [← squared F.val hq, ← squared F.val (by norm_num : (0:ℝ)≤4),←sq_abs (amp F.val q)]
  exact (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans cmp.le)).mpr cmp

theorem to_band (F : World) (low : D F ≤ π/32000) : InBand F := by
  intro q hq peak
  by_contra! no
  have out : q ≤ 1 ∨ 9 ≤ q := by
    rcases le_or_gt q 1 with a|a
    · exact Or.inl a
    exact Or.inr (no a)
  exact (closer F low hq out).not_ge (peak 4 (by norm_num))

theorem noisy (F : World) {e m : ℝ} (he : |earlier F - π/128|≤e)
    (hm : |center F - 1/64|≤m) (cost : e + π*m ≤ π/32000) : InBand F := by
  apply to_band
  rw [D,Mixture.residual]
  linarith [(abs_le.mp he).2, mul_le_mul_of_nonneg_left (abs_le.mp hm).1 pi_pos.le]

def Located (F : World) :=
  (∃ q ≥ (0:ℝ), ∀ z ≥ (0:ℝ), Mixture.speed (F.val 3) z ≤ Mixture.speed (F.val 3) q) ∧ InBand F

theorem locate (F : World) (low : D F ≤ π/32000) : Located F := by
  refine ⟨?_,to_band F low⟩
  have c : Continuous (F.val 3) := by
    obtain ⟨G,h⟩ := F
    obtain ⟨ι,fi,b,s,_,rfl⟩ := h
    exact continuous_iff_continuousAt.mpr fun y => (radial_first b s _ _ y).continuousAt
  have co : Continuous (Mixture.speed (F.val 3)) := by unfold Mixture.speed; fun_prop
  have p : (4:ℝ) ∈ Icc (1:ℝ) 9 := ⟨by norm_num,by norm_num⟩
  obtain ⟨q,hq,best⟩ := isCompact_Icc.exists_isMaxOn ⟨4,p⟩ co.continuousOn
  refine ⟨q,le_trans (by norm_num) hq.1,?_⟩
  intro v hv
  by_cases yes : v ∈ Icc (1:ℝ) 9
  · exact best yes
  have out : v≤1 ∨ 9≤v := by
    by_contra! bad
    exact yes ⟨bad.1.le,bad.2.le⟩
  exact (closer F low hv out).le.trans (best p)

end RingLab.Band
