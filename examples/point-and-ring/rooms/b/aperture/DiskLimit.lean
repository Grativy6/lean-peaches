import BandMargin
import Passage
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! At the example price h = 0.00075 the entire radius-two reference
passage is too small to distinguish these two flows with any near-axis
velocity probes after time 2.9. Even the time-one energy is the same. -/
noncomputable section
namespace RingLab.Aperture
open Real RingLab.Mixture

def outside : World := ⟨fun t => ω 4 (width 14 (1/2) t),by
  refine ⟨Unit,inferInstance,fun _ => 4,fun _ => 14,fun _ => by norm_num,?_⟩
  funext t q; simp [g]⟩

theorem equal_earlier : earlier outside = earlier original := by
  change pairing (ω 4 (width 14 (1/2) 1)) (ω 4 (width 14 (1/2) 1)) = earlier original
  rw [exact_reading.1,show width 14 (1/2) 1 = 16 by norm_num [width],
      (cross _ _ (by norm_num : (0:ℝ)<16) (by norm_num : (0:ℝ)<16)).2]
  ring

theorem different_band : ¬Band.Located outside := by
  have top (z : ℝ) (_ : 0 ≤ z) :
      Mixture.speed (outside.val 3) z ≤ Mixture.speed (outside.val 3) 10 := by
    change speedSq 4 (width 14 (1/2) 3) z ≤ speedSq 4 (width 14 (1/2) 3) 10
    rw [show width 14 (1/2) 3=20 by norm_num [width],show (10:ℝ)=20/2 by norm_num]
    rcases eq_or_ne z (20/2) with e|e
    · exact le_of_eq (by rw [e])
    exact (unique (by norm_num) (by norm_num) e).le
  intro h
  have bad := (h.2 10 (by norm_num) top).2
  linarith

theorem lifetime : passage 1 2 (1/2) 2 < 0.044 := by
  have hi : exp 1 < 2.72 := by linarith [exp_one_lt_d9]
  have inv : 0.018 < exp (-4) := by
    rw [exp_neg,lt_inv_comm₀ (by norm_num) (exp_pos 4)]
    rw [show (4:ℝ)=(↑(4:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le hi.le 4) (by norm_num)
  rw [total_passage _ (by norm_num) (by norm_num) (by norm_num),
      show z 2 2=4 by norm_num [z],scale,four]
  linarith only [mul_lt_mul_of_pos_left inv pi_pos,pi_lt_d2]

theorem reading_error_floor {j : ℝ} (p : 0 < j) (cap : j ≤ passage 1 2 (1/2) 2) :
    0.0035 < 0.00075/√j := by
  rw [lt_div_iff₀ (by positivity),←sq_lt_sq₀ (by positivity) (by norm_num),mul_pow,sq_sqrt p.le]
  linarith [cap.trans_lt lifetime]

private theorem box {q L U w C : ℝ} (hq : 0 ≤ q) (small : q ≤ 1/4)
    (hc : 0 < C) (hl : 1 ≤ L) (a : L ≤ w) (b : w ≤ U) :
    C/U^2*(1-(1/4)/L) ≤ ω C w q ∧ ω C w q ≤ C/L^2 := by
  have p : 0<L := by linarith
  have x : 0<w := by linarith
  have r : q/w ≤ (1/4)/L := div_le_div₀ (by norm_num) small p a
  have e : 1-(1/4)/L ≤ exp (-q/w) := by
    rw [neg_div];linarith [add_one_le_exp (-(q/w))]
  have m : 0 ≤ 1-(1/4)/L := sub_nonneg.mpr ((div_le_iff₀ p).mpr (by linarith))
  unfold ω
  constructor
  · exact mul_le_mul (div_le_div_of_nonneg_left hc.le (by positivity)
      (pow_le_pow_left₀ x.le b 2)) e m (by positivity)
  · exact (mul_le_of_le_one_right (by positivity : 0≤C/w^2)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) x.le))).trans
      (div_le_div_of_nonneg_left hc.le (by positivity) (pow_le_pow_left₀ p.le a 2))

theorem local_gap {q w : ℝ} (hq : 0 ≤ q) (small : q ≤ 1/4) (start : 7.8 ≤ w) :
    |ω 4 (w+12) q - ω 1 w q| < 0.007 := by
  rw [abs_lt]
  rcases le_total w 8.2 with h|h
  · have f := box hq small (by norm_num : (0:ℝ)<1) (by norm_num) start h
    have a := box hq small (by norm_num : (0:ℝ)<4) (by norm_num : (1:ℝ)≤19.8)
      (by linarith : 19.8≤w+12) (by linarith : w+12≤20.2)
    constructor <;> linarith
  rcases le_total w 9 with k|k
  · have f := box hq small (by norm_num : (0:ℝ)<1) (by norm_num) h k
    have a := box hq small (by norm_num : (0:ℝ)<4) (by norm_num : (1:ℝ)≤20.2)
      (by linarith : 20.2≤w+12) (by linarith : w+12≤21)
    constructor <;> linarith
  rcases le_total w 12 with l|l
  · have f := box hq small (by norm_num : (0:ℝ)<1) (by norm_num) k l
    have a := box hq small (by norm_num : (0:ℝ)<4) (by norm_num : (1:ℝ)≤21)
      (by linarith : 21≤w+12) (by linarith : w+12≤24)
    constructor <;> linarith
  have f := box hq small (by norm_num : (0:ℝ)<1) (by norm_num) l le_rfl
  have a := box hq small (by norm_num : (0:ℝ)<4) (by norm_num : (1:ℝ)≤24)
    (by linarith : 24≤w+12) le_rfl
  have fp : 0 ≤ ω 1 w q := by unfold ω; positivity
  have ap : 0 ≤ ω 4 (w+12) q := by unfold ω; positivity
  constructor <;> linarith only [fp,ap,f.2,a.2]

theorem disk {c x y j : ℝ} (hc : 2.9 ≤ c) (r : x^2+y^2 ≤ 1/4)
    (pos : 0<j) (pay : j ≤ passage 1 2 (1/2) 2) :
    (horizontal outside c x y-horizontal original c x y)^2 +
    (vertical outside c x y-vertical original c x y)^2 < (0.00075/√j)^2 := by
  have h : |outside.val c (x^2+y^2) - original.val c (x^2+y^2)| < 0.007 := by
    change |ω 4 (width 14 (1/2) c) (x^2+y^2) - ω 1 (width 2 (1/2) c) (x^2+y^2)| < _
    rw [show width 14 (1/2) c=width 2 (1/2) c+12 by unfold width;ring]
    exact local_gap (by positivity) r (by unfold width;linarith)
  have b := pow_le_pow_left₀ (abs_nonneg _) h.le 2
  rw [sq_abs] at b
  have u := mul_le_mul r b (sq_nonneg _) (by norm_num)
  have e := (sq_lt_sq₀ (by norm_num) (by positivity)).mpr (reading_error_floor pos pay)
  unfold horizontal vertical
  linarith only [e,u]

theorem reference_band : Band.Located original := by
  apply Band.locate
  change energyAt (classic+(-1:ℝ) • classic) 1 ≤ π/32000
  have k : classic+(-1:ℝ) • classic = 0 := by simp
  rw [k]
  simpa [energyAt,dot,pairing] using (show (0:ℝ)≤π/32000 by positivity)

#print axioms lifetime
#print axioms equal_earlier
#print axioms reference_band
#print axioms different_band
#print axioms disk
end RingLab.Aperture
