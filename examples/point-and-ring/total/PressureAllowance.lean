import PressureBand

/-! Compare against the outside speed more closely. The old constants
0.82 and 0.09 are replaced here by 0.803 and 0.0985. The pressure and
signed-turn premises are those of Room B's PressureBand. -/
noncomputable section
namespace RingLab.WidthReader
open Real Set RingLab.Mixture RingLab.Gauge RingLab.Band RingLab.FiniteWidth
variable {F : World} {q : ℝ} {n : ℕ}

theorem edges :
    (1:ℝ)/4 * exp (1-1/4) < 0.803^2 ∧
    (9:ℝ)/4 * exp (1-9/4) < 0.803^2 := by
  constructor
  · have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤3/8)
      (by norm_num)
    have b := pow_le_pow_left₀ (exp_pos _).le h 2
    rw [show (1:ℝ)-1/4=3/8+3/8 by norm_num,exp_add,←sq]
    linarith
  have a := abs_le.mp (exp_bound (x:=(1:ℝ)/4) (by norm_num) (n:=5) (by norm_num))
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  have b : 1.284 < exp (1/4) := by linarith [a.1]
  have h : 2.71828 < exp 1 := by linarith [exp_one_gt_d9]
  have prod := mul_lt_mul_of_pos_left b (exp_pos 1)
  rw [show (1:ℝ)-9/4= -(1+1/4) by norm_num,exp_neg,← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _), exp_add]
  linarith

theorem outer (hq : 0≤q) (out : q≤1 ∨ 9≤q) :
    |amp classic q| < 0.803*Band.crest := by
  have p := crest_pos
  apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,squared classic hq,Band.price_ratio,mul_pow,mul_comm ((0.803:ℝ)^2)]
  apply mul_lt_mul_of_pos_left _ (pow_pos p 2)
  rcases out with l|r
  · exact lt_of_le_of_lt (rise 1 one_pos (by linarith)) edges.1
  exact lt_of_le_of_lt (rise 9 (by norm_num) (by linarith)) edges.2

theorem band_of_error (bound : ∀ q ≥ (0:ℝ), |amp F.val q - amp classic q| < 0.0985*Band.crest) :
    Located F := by
  have comp (q : ℝ) (hq : 0≤q) (out : q≤1 ∨ 9≤q) :
      Mixture.speed (F.val 3) q < Mixture.speed (F.val 3) 4 := by
    have b := abs_lt.mp (bound q hq)
    have c := abs_lt.mp (bound 4 (by norm_num))
    have m := abs_lt.mp (outer hq out)
    change -(0.0985*Band.crest) < amp F.val 4 - Band.crest ∧
        amp F.val 4 - Band.crest < 0.0985*Band.crest at c
    have cmp : |amp F.val q| < amp F.val 4 := by
      rw [abs_lt];constructor <;> linarith
    rw [←squared F.val hq,←squared F.val (by norm_num : (0:ℝ)≤4),←sq_abs (amp F.val q)]
    exact (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans cmp.le)).mpr cmp
  have c : Continuous (F.val 3) := by
    obtain ⟨G,sol⟩ := F
    obtain ⟨ι,fi,b,s,_,rfl⟩ := sol
    exact continuous_iff_continuousAt.mpr fun y => (radial_first b s _ _ y).continuousAt
  have co : Continuous (Mixture.speed (F.val 3)) := by unfold Mixture.speed;fun_prop
  have inside : (4:ℝ) ∈ Icc (1:ℝ) 9 := ⟨by norm_num,by norm_num⟩
  obtain ⟨q,hq,best⟩ := isCompact_Icc.exists_isMaxOn ⟨4,inside⟩ co.continuousOn
  constructor
  · refine ⟨q,le_trans (by norm_num) hq.1,?_⟩
    intro z hz
    by_cases good : z ∈ Icc (1:ℝ) 9
    · exact best good
    have out : z≤1 ∨ 9≤z := by
      by_contra! b
      exact good ⟨b.1.le,b.2.le⟩
    exact (comp z hz out).le.trans (best inside)
  intro z hz top
  have nope : ¬(z≤1 ∨ 9≤z) := fun bad => (comp z hz bad).not_ge (top 4 (by norm_num))
  exact ⟨lt_of_not_ge (fun h => nope (.inl h)), lt_of_not_ge (fun h => nope (.inr h))⟩

theorem tighter {e d : ℝ} (cap : AtMost n F.val)
    (pressure : reading 1 F ≤ (1+e)/256) (turn : (1-d)/16 ≤ record 1 3 F)
    (price : ((n:ℝ)+1)*(e+2*d) ≤ 446/1000000) : Located F := by
  apply band_of_error
  intro q hq
  have p := speed_error hq cap
  have std : reading 1 original = 1/256 := by
    rw [(standard (by norm_num : (0:ℝ)≤1)).1];norm_num [widthAt]
  rw [receipt (by norm_num) F, std,show Axis.matchTime 1=3 by norm_num [Axis.matchTime],
    show widthAt 1=4 by norm_num [widthAt]] at p
  have low : (amp F.val q - amp classic q)^2 ≤ 446/(128*1000000:ℝ) := by
    have x : 0 < (n:ℝ)+1 := by positivity
    linarith only [price,p,mul_le_mul_of_nonneg_left turn x.le,
      mul_le_mul_of_nonneg_left pressure x.le]
  have pos := crest_pos
  rw [←sq_lt_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,crest_value]
  apply low.trans_lt
  field_simp
  linarith [exp_one_lt_d9]

end RingLab.WidthReader
