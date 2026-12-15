import AllowanceSeries

/-! Sufficient bound across measurement tolerances, using a smaller
interval at the start and a count only for the far tail. -/
noncomputable section
namespace RingLab.PressureMoments
open Real RingLab.Mixture RingLab.Gauge RingLab.Band RingLab.FiniteWidth
variable {F : World} {b d p q : ℝ} {n : ℕ}

theorem to_marks (meter : reading 1 F ≤ (1+p/1000000)/256)
    (rotation : (1-d/1000000)/16 ≤ record 1 3 F) :
    256*well (diff F) 1 ≤ (p+2*d)/1000000 ∧ 16*turn (diff F) 1 3 ≤ d/1000000 := by
  have ref := standard (by norm_num : (0:ℝ)≤1)
  rw [show Axis.matchTime 1=3 by norm_num [Axis.matchTime],
      show widthAt 1=4 by norm_num [widthAt]] at ref
  constructor
  · rw [diff,receipt (by norm_num),ref.1,
        show Axis.matchTime 1=3 by norm_num [Axis.matchTime],
        show widthAt 1=4 by norm_num [widthAt]]
    linarith only [meter,rotation]
  · rw [diff,affine_turn realized_classic F.property (by norm_num) (by norm_num)]
    have a : turn classic 1 3=1/(4*4) := ref.2
    rw [a]
    rw [record] at rotation
    linarith only [rotation]

theorem after_four (late : 16≤q) : |amp classic q| < 0.45*Band.crest := by
  have p := crest_pos
  apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,squared classic (by linarith),Band.price_ratio,mul_pow,mul_comm ((0.45:ℝ)^2)]
  apply mul_lt_mul_of_pos_left _ (pow_pos p 2)
  apply lt_of_le_of_lt (rise 16 (by norm_num) (by linarith))
  rw [show (1:ℝ)-16/4 = -((3:ℕ)*1) by norm_num,exp_neg,exp_nat_mul,
    ← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  have big := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.71)
    (by linarith [exp_one_gt_d9] : (2.71:ℝ) ≤ exp 1) 3
  linarith only [big]

theorem inside_twelve (limit : b≤400) (cost : 256*well (diff F) 1 ≤ b/1000000)
    (hq : 0≤q) (mid : q≤144) (out : q≤1 ∨ 9≤q) :
    |amp F.val q| < 0.935 * Band.crest := by
  have v {r : ℝ} (hr : 0 ≤ r) (top : q≤r^2) :
      |amp F.val q| - |amp classic q| ≤ r*0.033*Band.crest := by
    apply (abs_sub_abs_le_abs_sub _ _).trans
    rw [abs_sub_comm, ← signed]
    obtain ⟨ι,fi,c,a,ha,eq⟩ := realized_diff F
    rw [eq] at cost ⊢
    exact local_speed c a ha limit cost hq hr top
  rcases le_total q 16 with k|k
  · linarith only [WidthReader.outer hq out,v (r:=4) (by norm_num) (by linarith)]
  linarith only [after_four k,v (r:=12) (by norm_num) (by linarith),crest_pos]

def margin (b d : ℝ) := 995499-150*b-d

theorem tail_price (cap : AtMost n F.val) (cost : 256*well (diff F) 1 ≤ b/1000000)
    (hb : 0≤b) (pos : 0≤margin b d)
    (check : 21747000*((n:ℝ)+1)*b ≤ margin b d ^ 2)
    (late : 144 ≤ q) :
    |amp F.val q| < (1-load b d) * Band.crest := by
  have c := crest_pos
  have pay : (amp F.val q-amp classic q)^2 ≤ 2*((n:ℝ)+1)*(b/(256*1000000)) :=
    (speed_error (by linarith : 0≤q) cap).trans (mul_le_mul_of_nonneg_left
      (show well (diff F) 1 ≤ b/(256*1000000) by linarith only [cost]) (by positivity))
  have err : |amp F.val q-amp classic q| ≤ margin b d / 1000000 * Band.crest := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,crest_value,div_pow]
    apply pay.trans
    have up := mul_le_mul_of_nonneg_right (show 8*exp 1 ≤ 21.747 by linarith [exp_one_lt_d9])
      (show (0:ℝ) ≤ ((n:ℝ)+1)*b by positivity)
    field_simp
    linarith only [up,check]
  unfold load
  unfold margin at err
  linarith only [err,faded late,abs_sub_abs_le_abs_sub (amp F.val q) (amp classic q)]

theorem metered (hp : 0 ≤ p) (hd : 0≤d) (limit : p+2*d ≤ 400)
    (meter : reading 1 F ≤ (1+p/1000000)/256)
    (rotation : (1-d/1000000)/16 ≤ record 1 3 F)
    (cap : AtMost n F.val)
    (check : 21747000*((n:ℝ)+1)*(p+2*d) ≤ margin (p+2*d) d ^ 2) : Located F := by
  obtain ⟨cost,meas⟩ := to_marks meter rotation
  have low : (1-load (p+2*d) d) * Band.crest < amp F.val 4 := by
    obtain ⟨ι,fi,c,a,ha,eq⟩ := realized_diff F
    rw [eq] at cost meas
    have b := wide_crest c a ha limit cost meas
    rw [← eq, signed,← show Band.crest = amp classic 4 from rfl] at b
    linarith only [b]
  apply WidthReader.band_of_rival
  intro q hq out
  have h : |amp F.val q| < amp F.val 4 := by
    apply lt_trans _ low
    rcases le_total q 144 with r|r
    · apply lt_of_lt_of_le (inside_twelve limit cost hq r out)
      apply mul_le_mul_of_nonneg_right _ crest_pos.le
      unfold load
      linarith
    exact tail_price cap cost (by positivity) (by unfold margin; linarith) check r
  rw [← squared F.val hq,← squared F.val (by norm_num : (0:ℝ)≤4),←sq_abs (amp F.val q)]
  exact (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h.le)).mpr h

end RingLab.PressureMoments
