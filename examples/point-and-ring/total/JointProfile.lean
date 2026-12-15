import WindowBudget
import WidthPPM

/-! Control two errors with one pressure reading. The separation condition
is on *squared* radii and permits equality at the outer edge. -/
noncomputable section
namespace RingLab.WidthReader
open Real Finset RingLab.FiniteWidth RingLab.Mixture RingLab.Gauge RingLab.Band

variable {ι : Type} [Fintype ι] {F : World} {p q : ℝ} {n : ℕ}

theorem joint_profile (c a : ι → ℝ) (ha : ∀ i, 0<a i)
    (hp : 0≤p) (gap : 9*p ≤ 4*q) :
    Mixture.speed (g c a (1/2) 3) p + 5/9 * Mixture.speed (g c a (1/2) 3) q ≤
    2*(Fintype.card ι:ℝ)*well (g c a (1/2)) 3 := by
  let u (i : ι) := width (a i) (1/2) 3
  let v i := ω 1 (u i)
  have ht : (0:ℝ) ≤ 3 := by norm_num
  have pos (i : ι) : 0 < u i := positive (ha i) (by norm_num) ht
  have cv (i : ι) : Continuous (v i) := by unfold v ω; fun_prop
  have pr (i j : ι) : Good (v i) (v j) := (Gauge.atom (pos i) (pos j) 1 1).1
  have f : Realized (g c a (1/2)) := ⟨ι,inferInstance,c,a,ha,rfl⟩
  have shift (d : ℝ) (_hd : 0≤d) :
      ∃ b, ∀ x, FiniteWidth.mix univ v b x = g c a (1/2) 3 (x+d) := by
    refine ⟨fun i => c i * exp (-d/u i),?_⟩
    intro x
    unfold FiniteWidth.mix g
    apply sum_congr rfl
    intro i _
    change c i * exp (-d/u i) * ω 1 (u i) x = ω (c i) (u i) (x+d)
    rw [ω,ω,show -(x+d)/u i= -d/u i + -x/u i by ring,exp_add]
    ring
  have x := two_windows univ v cv pr (Gauge.finite ht f f) shift hp (by linarith : p ≤ q)
  rw [card_univ] at x
  have z := mul_le_mul_of_nonneg_right gap (sq_nonneg (g c a (1/2) 3 q))
  unfold Mixture.speed well innerP
  unfold FiniteWidth.dot at x
  linarith only [x,z]

def err (F : World) (p : ℝ) := |amp F.val p - amp classic p|

theorem joint_profile_error (hp : 0≤p) (gap : 9*p ≤ 4*q) (cap : AtMost n F.val) :
    err F p ^ 2 + 5/9 * err F q ^ 2 ≤
      2*((n:ℝ)+1)*well (classic + (-1:ℝ) • F.val) 1 := by
  have e {z : ℝ} (hz : 0≤z) : err F z ^ 2 =
      Mixture.speed ((classic + (-1:ℝ) • F.val) 3) z := by
    rw [← squared _ hz, err, sq_abs]
    simp only [amp,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e hp,e (by linarith : 0≤q)]
  obtain ⟨κ,fin,b,a,sz,h,eq⟩ := residual_count cap
  rw [eq]
  have ct : (Fintype.card κ:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast sz
  apply (joint_profile b a h hp gap).trans
  apply mul_le_mul (mul_le_mul_of_nonneg_left ct (by norm_num))
    (contract b a h (by norm_num) (by norm_num)) (well_nonneg _ _) (by positivity)

theorem joint_loss (hp : 0≤p) (gap : 9*p ≤ 4*q) (cap : AtMost n F.val) :
    (err F p + err F q)^2 ≤
      14/5 * (2*((n:ℝ)+1)*well (classic + (-1:ℝ) • F.val) 1) := by
  linarith only [joint_profile_error hp gap cap, sq_nonneg (9*err F p - 5*err F q)]

theorem joint_margin {e d : ℝ} (cap : AtMost n F.val)
    (pressure : reading 1 F ≤ (1+e)/256) (turn : (1-d)/16 ≤ record 1 3 F)
    (price : ((n:ℝ)+1)*(e+2*d) ≤ 638/1000000) (hp : 0≤p) (gap : 9*p ≤ 4*q) :
    err F p + err F q < 0.1971 * Band.crest := by
  have b := joint_loss hp gap cap
  have std : reading 1 original = 1/256 := by
    rw [(standard (by norm_num : (0:ℝ)≤1)).1];norm_num [widthAt]
  rw [receipt (by norm_num) F, std,show Axis.matchTime 1=3 by norm_num [Axis.matchTime],
    show widthAt 1=4 by norm_num [widthAt]] at b
  have low : (err F p + err F q)^2 ≤ (14/5)*(638/(128*1000000:ℝ)) := by
    have x : 0 < (n:ℝ)+1 := by positivity
    linarith only [price,b,mul_le_mul_of_nonneg_left turn x.le,
      mul_le_mul_of_nonneg_left pressure x.le]
  have pos := crest_pos
  have k (z : ℝ) : 0 ≤ err F z := abs_nonneg _
  rw [← sq_lt_sq₀ (add_nonneg (k p) (k q)) (by positivity),mul_pow,crest_value]
  apply low.trans_lt
  field_simp
  linarith [exp_one_lt_d9]

end RingLab.WidthReader
