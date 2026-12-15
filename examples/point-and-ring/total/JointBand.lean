import JointProfile

/-! Compare a rival radius and the reference crest under one pressure
allowance. A reading outside the test's scope keeps its meaning. -/
noncomputable section
namespace RingLab.WidthReader
open Real Set RingLab.FiniteWidth RingLab.Mixture RingLab.Gauge RingLab.Band
variable {F : World} {q : ℝ} {n : ℕ}

theorem exact_edges :
    (1:ℝ)/4 * exp (1-1/4) < 0.8029^2 ∧
    (9:ℝ)/4 * exp (1-9/4) < 0.8029^2 := by
  constructor
  · have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤3/8)
      (by norm_num)
    have b := pow_le_pow_left₀ (exp_pos _).le h 2
    rw [show (1:ℝ)-1/4=3/8+3/8 by norm_num,exp_add,←sq]
    linarith
  have a := abs_le.mp (exp_bound (x:=(1:ℝ)/4) (by norm_num) (n:=7) (by norm_num))
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  have b : 1.28402 < exp (1/4) := by linarith [a.1]
  have h : 2.71828 < exp 1 := by linarith [exp_one_gt_d9]
  have prod := mul_lt_mul_of_pos_left b (exp_pos 1)
  rw [show (1:ℝ)-9/4= -(1+1/4) by norm_num,exp_neg,← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _), exp_add]
  linarith

theorem sharper_outer (hq : 0≤q) (out : q≤1 ∨ 9≤q) :
    |amp classic q| < 0.8029*Band.crest := by
  have p := crest_pos
  apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,squared classic hq,Band.price_ratio,mul_pow,mul_comm ((0.8029:ℝ)^2)]
  apply mul_lt_mul_of_pos_left _ (pow_pos p 2)
  rcases out with l|r
  · exact lt_of_le_of_lt (rise 1 one_pos (by linarith)) exact_edges.1
  exact lt_of_le_of_lt (rise 9 (by norm_num) (by linarith)) exact_edges.2

theorem band_of_rival (better : ∀ q ≥ (0:ℝ), q≤1 ∨ 9≤q →
    Mixture.speed (F.val 3) q < Mixture.speed (F.val 3) 4) : Located F := by
  have c : Continuous (F.val 3) := by
    obtain ⟨G,sol⟩ := F
    obtain ⟨ι,fi,b,s,_,rfl⟩ := sol
    exact continuous_iff_continuousAt.mpr fun y => (radial_first b s _ _ y).continuousAt
  have co : Continuous (Mixture.speed (F.val 3)) := by unfold Mixture.speed;fun_prop
  have inside : (4:ℝ) ∈ Icc (1:ℝ) 9 := ⟨by norm_num,by norm_num⟩
  obtain ⟨z,hz,best⟩ := isCompact_Icc.exists_isMaxOn ⟨4,inside⟩ co.continuousOn
  constructor
  · refine ⟨z,le_trans (by norm_num) hz.1,?_⟩
    intro x hx
    by_cases good : x ∈ Icc (1:ℝ) 9
    · exact best good
    have out : x≤1 ∨ 9≤x := by
      by_contra! b
      exact good ⟨b.1.le,b.2.le⟩
    exact (better x hx out).le.trans (best inside)
  intro x hx top
  have nope : ¬(x≤1 ∨ 9≤x) := fun bad => (better x hx bad).not_ge (top 4 (by norm_num))
  exact ⟨lt_of_not_ge (fun h => nope (.inl h)), lt_of_not_ge (fun h => nope (.inr h))⟩

theorem joint_better (hq : 0≤q) (out : q≤1 ∨ 9≤q)
    (h : err F 4 + err F q < 0.1971 * Band.crest) :
    Mixture.speed (F.val 3) q < Mixture.speed (F.val 3) 4 := by
  have v : amp classic 4 - amp F.val 4 ≤ err F 4 := by
    rw [err,abs_sub_comm]; exact le_abs_self _
  have w := abs_sub_abs_le_abs_sub (amp F.val q) (amp classic q)
  change Band.crest - amp F.val 4 ≤ err F 4 at v
  change |amp F.val q| - |amp classic q| ≤ err F q at w
  have cmp : |amp F.val q| < amp F.val 4 := by linarith only [sharper_outer hq out,v,w,h]
  rw [←squared F.val hq,←squared F.val (by norm_num : (0:ℝ)≤4),←sq_abs (amp F.val q)]
  exact (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans cmp.le)).mpr cmp

theorem shared {e d : ℝ} (cap : AtMost n F.val)
    (pressure : reading 1 F ≤ (1+e)/256) (turn : (1-d)/16 ≤ record 1 3 F)
    (price : ((n:ℝ)+1)*(e+2*d) ≤ 638/1000000) : Located F := by
  apply band_of_rival
  intro q hq out
  apply joint_better hq out
  rcases out with h|h
  · rw [add_comm]
    exact joint_margin cap pressure turn price hq (by linarith)
  exact joint_margin cap pressure turn price (by norm_num) (by linarith)

def jointly (n p d : ℕ) := decide (used n p d ≤ 638)

theorem joint_ppm {p d : ℕ}
    (cap : AtMost n F.val)
    (pressure : reading 1 F ≤ (1+(p:ℝ)/1000000)/256)
    (turn : (1-(d:ℝ)/1000000)/16 ≤ record 1 3 F)
    (allow : jointly n p d = true) : Located F := by
  apply shared cap pressure turn
  rw [jointly, decide_eq_true_eq] at allow
  have eq : ((n:ℝ)+1)*(p/1000000 + 2*(d/1000000)) = (used n p d:ℝ) / 1000000 := by
    unfold used
    push_cast
    ring
  rw [eq,div_le_div_iff_of_pos_right (by norm_num)]
  exact_mod_cast allow

theorem retained (n p d : ℕ) (h : fits n p d = true) : jointly n p d = true := by
  simpa only [jointly,decide_eq_true_eq] using
    le_trans (show used n p d ≤ 446 from of_decide_eq_true h) (by decide : 446 ≤ 638)

theorem first_gain (n p d : ℕ) : (fits n p d = false ∧ jointly n p d = true) ↔
    446 < used n p d ∧ used n p d ≤ 638 := by
  simp [fits,jointly]

theorem joint_ten (n : ℕ) : jointly n 10 10 = true ↔ n ≤ 20 := by
  rw [jointly,decide_eq_true_eq,used]
  omega

theorem twenty {F : World} (cap : AtMost 20 F.val)
    (pressure : reading 1 F ≤ 1.00001/256)
    (turn : 0.99999/16 ≤ record 1 3 F) : Located F := by
  refine joint_ppm (p:=10) (d:=10) cap ?_ ?_ (by decide)
  · convert pressure using 1; norm_num
  convert turn using 1; norm_num

theorem return_rows :
    (fits 14 10 10 = false ∧ jointly 14 10 10 = true) ∧
    jointly 20 10 10 = true ∧ jointly 21 10 10 = false ∧
    used 21 9 10 = 638 ∧ jointly 21 9 10 = true ∧ jointly 21 10 9 = true := by decide

end RingLab.WidthReader
