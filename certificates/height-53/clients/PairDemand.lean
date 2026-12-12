import clients.Enhanced
import clients.ModulusRatio
import clients.HeightCertificate

/-! The same comparison works at every scale. In particular, its
separation loss is independent of the input rows and of the scale. -/
noncomputable section
namespace CleanPeaches.SecondRow
open Horizontal HeightClient MovingScale

theorem Pair.demand (z : Pair) {a : ℝ} {n : ℕ} (big : 1 ≤ a) (stop : a^2 ≤ n)
    {s : ℂ} (high : 1/2 < s.re) (zero : riemannZeta s = 0) :
    2*Real.log a - 1/48 ≤ ‖s*(s+1)‖ * fullPrice z a n := by
  obtain ⟨u,r,sp,up,sum,im,common,gap,rp,limit,height,off,uoff,other⟩ := companion high zero
  have below := sharp_separated sp up sum im gap rp.le limit height big
  have above := z.difference sp up common gap rp.le limit off uoff zero other
    (zero_lt_one.trans_le big) stop
  apply le_of_mul_le_mul_right _ rp
  exact (below.trans (mul_le_mul_of_nonneg_left above (norm_nonneg _))).trans_eq (by ring)

theorem Pair.certify (z : Pair) {a T price : ℝ} {n : ℕ} (big : 1 ≤ a) (stop : a^2 ≤ n)
    (upper : fullPrice z a n ≤ price) (nn : 0 ≤ price)
    (paid : (T^2+4)*price < 2*Real.log a - 1/48) : UpTo T := by
  apply HeightCertificate.upTo_of_right
  intro s high height zero
  have small : s.re < 1 := lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h zero
  have h := (z.demand big stop high zero).trans (mul_le_mul_of_nonneg_left upper (norm_nonneg _))
  exact paid.not_ge (h.trans (mul_le_mul_of_nonneg_right
    (HeightCertificate.product high small height) nn))

theorem ten : (227:ℝ)/50 ≤ 2*Real.log 10 - 1/48 := by
  rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_five_gt_d9,Real.log_two_gt_d9]

theorem rh_of_pairs (h : ∀ L : ℝ, 0 < L → ∃ (z : Pair) (a : ℝ) (n : ℕ) (p : ℝ),
    1 ≤ a ∧ a^2 ≤ n ∧ fullPrice z a n ≤ p ∧ 0 ≤ p ∧ L * p < 2*Real.log a-1/48) :
    _root_.RiemannHypothesis := by
  apply all_heights_iff.mp
  intro K
  obtain ⟨z,a,n,p,b,stop,cap,nn,ok⟩ := h ((K:ℝ)^2+4) (by positivity)
  exact ⟨K,le_rfl,z.certify b stop cap nn ok⟩

end CleanPeaches.SecondRow
