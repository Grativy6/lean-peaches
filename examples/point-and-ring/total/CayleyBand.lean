import CayleyCrest

/-! A mixture-level proof of Room B's pressure-and-turn guarantee.
No kernel measurements or auxiliary operator bounds in the hypotheses. -/
noncomputable section
namespace RingLab.PressureMoments
open Real RingLab.Mixture RingLab.Gauge RingLab.Band RingLab.FiniteWidth
variable {q : ℝ} {F : World} {n : ℕ}

def diff (F : World) : Flow := classic + (-1:ℝ) • F.val

theorem signed (F : World) (q : ℝ) :
    amp (diff F) q = amp classic q - amp F.val q := by
  simp only [amp,diff,Pi.smul_apply,Pi.add_apply,smul_eq_mul];ring

theorem paid {p d : ℝ} (hp : 0≤p)
    (bill : p+2*d≤30)
    (meter : reading 1 F ≤ (1+p/1000000)/256)
    (rotation : (1-d/1000000)/16 ≤ record 1 3 F) :
    256*well (diff F) 1 ≤ 0.000030 ∧ 16*turn (diff F) 1 3 ≤ 0.000015 := by
  have ref := standard (by norm_num : (0:ℝ)≤1)
  rw [show Axis.matchTime 1=3 by norm_num [Axis.matchTime],
      show widthAt 1=4 by norm_num [widthAt]] at ref
  constructor
  · rw [diff,receipt (by norm_num),ref.1,
        show Axis.matchTime 1=3 by norm_num [Axis.matchTime],
        show widthAt 1=4 by norm_num [widthAt]]
    linarith only [meter,rotation,bill]
  · rw [diff,affine_turn realized_classic F.property (by norm_num) (by norm_num)]
    have a : turn classic 1 3=1/(4*4) := ref.2
    rw [a]
    rw [record] at rotation
    linarith only [hp,bill,rotation]

theorem realized_diff (F : World) : Realized (diff F) :=
  Mixture.plus realized_classic (Mixture.times (-1) F.property)

theorem at_two (cost : 256*well (diff F) 1 ≤ 0.000030)
    (meas : 16*turn (diff F) 1 3 ≤ 0.000015) :
    0.991 * Band.crest < amp F.val 4 := by
  obtain ⟨ι,fi,c,a,ha,eq⟩ := realized_diff F
  rw [eq] at cost meas
  have b := crest_error c a ha cost meas
  rw [← eq, signed,← show Band.crest = amp classic 4 from rfl] at b
  linarith

theorem near (cost : 256*well (diff F) 1 ≤ 0.000030)
    (hq : 0≤q) (mid : q≤144) (out : q≤1 ∨ 9≤q) :
    |amp F.val q| < 0.913*Band.crest := by
  obtain ⟨κ,fk,e,w,hw,re⟩ := realized_diff F
  rw [re] at cost
  have v := near_error e w hw cost hq mid
  rw [← re,signed,abs_sub_comm] at v
  linarith only [abs_sub_abs_le_abs_sub (amp F.val q) (amp classic q), v, WidthReader.outer hq out]

theorem faded (late : 144≤q) : |amp classic q| < 0.000001*Band.crest := by
  have p := crest_pos
  apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,squared classic (by linarith),Band.price_ratio,mul_pow,mul_comm ((0.000001:ℝ)^2)]
  apply mul_lt_mul_of_pos_left _ (pow_pos p 2)
  apply lt_of_le_of_lt (rise 144 (by norm_num) (by linarith))
  rw [show (1:ℝ)-144/4 = -((35:ℕ)*1) by norm_num,exp_neg,exp_nat_mul,
    ← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  have big := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7)
    (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 35
  linarith only [big]

theorem far (cost : 256*well (diff F) 1 ≤ 0.000030) (late : 144≤q)
    (cap : AtMost n F.val) (count : n≤1504) : |amp F.val q| < 0.991*Band.crest := by
  have pos := crest_pos
  have err := speed_error (by linarith : 0≤q) cap
  have cn : (n:ℝ) ≤ 1504 := by exact_mod_cast count
  have up : (amp F.val q-amp classic q)^2 ≤ 2*1505*0.000030/256 := by
    have m : 2*((n:ℝ)+1)*well (diff F) 1 ≤ 2*1505*(0.000030/256) :=
      mul_le_mul (by linarith) (by linarith only [cost]) (well_nonneg _ _) (by norm_num)
    exact err.trans (by rw [mul_div_assoc]; exact m)
  have small : |amp F.val q-amp classic q| < 0.9909 * Band.crest := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,crest_value]
    apply up.trans_lt
    field_simp
    linarith [exp_one_lt_d9]
  linarith only [abs_sub_abs_le_abs_sub (amp F.val q) (amp classic q),small,faded late,pos]

theorem inside {p d : ℝ} (hp : 0≤p) (bill : p+2*d≤30)
    (meter : reading 1 F ≤ (1+p/1000000)/256)
    (rotation : (1-d/1000000)/16 ≤ record 1 3 F)
    (cap : AtMost n F.val) (count : n≤1504) : Located F := by
  obtain ⟨cost,meas⟩ := paid hp bill meter rotation
  have low := at_two cost meas
  apply WidthReader.band_of_rival
  intro q hq out
  have h : |amp F.val q| < amp F.val 4 := by
    rcases le_total q 144 with r|r
    · linarith only [low,near cost hq r out,crest_pos]
    exact (far cost r cap count).trans low
  rw [← squared F.val hq,← squared F.val (by norm_num : (0:ℝ)≤4),←sq_abs (amp F.val q)]
  exact (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h.le)).mpr h

theorem fifteen_hundred_four
    (meter : reading 1 F ≤ 1.00001/256)
    (rotation : 0.99999/16 ≤ record 1 3 F)
    (cap : AtMost 1504 F.val) : Located F := by
  refine inside (p:=10) (d:=10) (by norm_num) (by norm_num) ?_ ?_ cap le_rfl
  · convert meter using 1; norm_num
  convert rotation using 1; norm_num

end RingLab.PressureMoments
