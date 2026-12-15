import WidthDecay
import BandMargin

/-! A uniform pressure-and-rotation guarantee with no kinetic-energy
reading. The source family has a supplied bound on component count. -/
noncomputable section
namespace RingLab.FiniteWidth
open Real Set RingLab.Mixture RingLab.Gauge RingLab.Band

def AtMost (n : ℕ) (F : Flow) :=
  ∃ (ι : Type) (_ : Fintype ι) (c a : ι → ℝ), Fintype.card ι ≤ n ∧
    (∀ i, 0<a i) ∧ F = g c a (1/2)

variable {F : World} {n : ℕ}

theorem residual_count (cap : AtMost n F.val) :
    AtMost (n+1) (classic + (-1:ℝ) • F.val) := by
  obtain ⟨ι,fi,c,a,b,h,e⟩ := cap
  refine ⟨Unit ⊕ ι,inferInstance,Sum.elim (fun _ => 1) (fun i => -c i),
    Sum.elim (fun _ => 2) a,?_,?_,?_⟩
  · simp only [Fintype.card_sum,Fintype.card_unit]; omega
  · rintro (_|j)
    · norm_num
    · exact h j
  rw [e]
  funext t q
  simp [g,Fintype.sum_sum_type,classic,ω,neg_div,neg_mul]

theorem speed_error {q : ℝ} (hq : 0≤q) (cap : AtMost n F.val) :
    (amp F.val q - amp classic q)^2 ≤
      2*((n:ℝ)+1)*well (classic + (-1:ℝ) • F.val) 1 := by
  have e : (amp F.val q - amp classic q)^2 =
      Mixture.speed ((classic + (-1:ℝ) • F.val) 3) q := by
    rw [← squared _ hq]
    simp only [amp,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e]
  obtain ⟨ι,fi,c,a,b,h,eq⟩ := residual_count cap
  rw [eq]
  have ct : (Fintype.card ι:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast b
  apply (profile c a h (by norm_num : (0:ℝ)≤3) hq).trans
  apply mul_le_mul (mul_le_mul_of_nonneg_left ct (by norm_num))
    (contract c a h (by norm_num) (by norm_num)) (well_nonneg _ _) (by positivity)

theorem error_pays {e d : ℝ} (cap : AtMost n F.val)
    (pressure : reading 1 F ≤ (1+e)/256)
    (turn : (1-d)/16 ≤ record 1 3 F)
    (price : ((n:ℝ)+1)*(e+2*d) ≤ 1/3000)
    {q : ℝ} (hq : 0≤q) :
    |amp F.val q - amp classic q| < 0.09*Band.crest := by
  have p := speed_error hq cap
  have std : reading 1 original = 1/256 := by
    rw [(standard (by norm_num : (0:ℝ)≤1)).1];norm_num [widthAt]
  rw [receipt (by norm_num) F, std,show Axis.matchTime 1=3 by norm_num [Axis.matchTime],
    show widthAt 1=4 by norm_num [widthAt]] at p
  have low : (amp F.val q - amp classic q)^2 ≤ 1/384000 := by
    have x : 0 < (n:ℝ)+1 := by positivity
    linarith only [price,p,mul_le_mul_of_nonneg_left turn x.le,
      mul_le_mul_of_nonneg_left pressure x.le]
  have pos := crest_pos
  rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,crest_value]
  apply low.trans_lt
  have h : exp 1 < 3 := by linarith [exp_one_lt_d9]
  field_simp
  linarith

theorem locate (F : World)
    (bound : ∀ q ≥ (0:ℝ), |amp F.val q - amp classic q| < 0.09*Band.crest) :
    Located F := by
  have close (q : ℝ) (hq : 0 ≤ q) (h : q≤1 ∨ 9≤q) :
      Mixture.speed (F.val 3) q < Mixture.speed (F.val 3) 4 := by
    have a := abs_lt.mp (bound q hq)
    have b := abs_lt.mp (bound 4 (by norm_num))
    change -(0.09*Band.crest) < amp F.val 4-Band.crest ∧ amp F.val 4-Band.crest < 0.09*Band.crest at b
    have e : |amp F.val q| < amp F.val 4 := by
      rw [abs_lt]; constructor <;> linarith [abs_lt.mp (Band.outside hq h),crest_pos]
    rw [← squared _ hq,← squared _ (by norm_num : (0:ℝ)≤4),←sq_abs (amp F.val q)]
    exact (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans e.le)).mpr e
  constructor
  · have c : Continuous (F.val 3) := by
      obtain ⟨G,ι,fi,w,a,_,rfl⟩ := F
      exact continuous_iff_continuousAt.mpr fun q => (radial_first w a _ _ q).continuousAt
    have co : Continuous (Mixture.speed (F.val 3)) := by unfold Mixture.speed; fun_prop
    have at4 : (4:ℝ) ∈ Icc (1:ℝ) 9 := by constructor <;> norm_num
    obtain ⟨q,hq,best⟩ := isCompact_Icc.exists_isMaxOn ⟨4,at4⟩ co.continuousOn
    refine ⟨q,le_trans (by norm_num) hq.1,?_⟩
    intro z hz
    rcases le_total z 1 with l|l
    · exact (close z hz (.inl l)).le.trans (best at4)
    rcases le_total 9 z with r|r
    · exact (close z hz (.inr r)).le.trans (best at4)
    exact best ⟨l,r⟩
  intro z hz best
  have nope : ¬(z≤1 ∨ 9≤z) := fun h => (close z hz h).not_ge (best 4 (by norm_num))
  exact ⟨lt_of_not_ge fun h => nope (.inl h), lt_of_not_ge fun h => nope (.inr h)⟩

theorem pressure_band {e d : ℝ} (cap : AtMost n F.val)
    (pressure : reading 1 F ≤ (1+e)/256)
    (turn : (1-d)/16 ≤ record 1 3 F)
    (price : ((n:ℝ)+1)*(e+2*d) ≤ 1/3000) : Located F :=
  locate F fun _ hq => error_pays cap pressure turn price hq

theorem nine (cap : AtMost 9 F.val) (pressure : reading 1 F ≤ 1.00001/256)
    (turn : 0.99999/16 ≤ record 1 3 F) : Located F := by
  apply pressure_band (e:=0.00001) (d:=0.00001) cap
  · convert pressure using 1; norm_num
  · convert turn using 1; norm_num
  · norm_num

#print axioms speed_error
#print axioms pressure_band
#print axioms nine
end RingLab.FiniteWidth
