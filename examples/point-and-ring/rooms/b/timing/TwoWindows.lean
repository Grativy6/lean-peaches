import ReferencePrice
import ClockBounds

/-! Three one-shot sign experiments on the same lossless clock.
The common angular reference may be bought out of the same charge.
No reading, spending or angle correction carries across times. -/
noncomputable section
namespace RingLab.Windows
open Real RingLab.Frame RingLab.Reference

def canRead (t : ℝ) : Prop :=
  Possible (speed t) (speed t) prior 0.00093 0.01 (charge t)

private theorem angle : 0 ≤ prior ∧ prior ≤ π/8 := by
  unfold prior; constructor <;> linarith [pi_pos]

private theorem first : canRead 0.63 := by
  obtain ⟨⟨u,_⟩,⟨b,_⟩⟩ := early
  have hu : 0 < speed 0.63 := by linarith
  have hb : 0 < charge 0.63 := by linarith
  have h : 0.02384 ≤ margin (speed 0.63) (speed 0.63) prior := by
    rw [margin, ← mul_sub]
    have factor : 0.43223 ≤ cos (4*prior) - sin (4*prior) := by linarith [dial]
    exact le_trans (by norm_num : (0.02384:ℝ) ≤ 0.05517 * 0.43223)
      (mul_le_mul u factor (by norm_num) hu.le)
  refine Or.inl ((price hu hu.le angle.1 (by norm_num) hb).mpr ?_)
  rw [effective, min_eq_left angle.2]
  refine ⟨by linarith, ?_⟩
  exact lt_of_lt_of_le (by norm_num : 16 * (0.00093:ℝ)^2 < 0.02458 * 0.02384^2)
    (mul_le_mul b (pow_le_pow_left₀ (by norm_num) h 2) (by norm_num) hb.le)

private theorem last : canRead 0.86 := by
  obtain ⟨⟨u,_⟩,⟨b,_⟩⟩ := late
  have hu : 0 < speed 0.86 := by linarith
  have h : 0.02903 ≤ margin (speed 0.86) (speed 0.86) 0.089 := by
    rw [margin, ← mul_sub]
    have factor : 0.58875 ≤ cos (4*0.089) - sin (4*0.089) := by linarith [paidAngle]
    exact le_trans (by norm_num : (0.02903:ℝ) ≤ 0.04931 * 0.58875)
      (mul_le_mul u factor (by norm_num) hu.le)
  have hb : 0 < charge 0.86 - fee 0.01 0.089 := by unfold fee; linarith
  refine Or.inr ⟨fee 0.01 0.089, by norm_num [fee], sub_pos.mp hb, ?_⟩
  rw [tolerance (by norm_num) (by norm_num), min_eq_right (by unfold prior; linarith [pi_gt_d2])]
  apply (price hu hu.le (by norm_num) (by norm_num) hb).mpr
  rw [effective,min_eq_left (by linarith [pi_gt_d2])]
  refine ⟨by linarith, ?_⟩
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2) hb.le)
  unfold fee
  linarith

private theorem bracket {U : ℝ} (lo : 0.052066 ≤ U) (hi : U ≤ 0.052067) :
    0.030251 ≤ margin U U 0.0905 ∧ margin U U 0.0905 ≤ 0.030262 ∧
    0 < margin U U 0.09068 ∧ balance U U 0.00093 0.01 0.0905 < 0 ∧
    0 < balance U U 0.00093 0.01 0.09068 := by
  have hu : 0 < U := by linarith
  have lower : 0.030251 ≤ margin U U 0.0905 := by
    rw [margin, ← mul_sub]
    have h : 0.58102 ≤ cos (4*0.0905) - sin (4*0.0905) := by linarith [lowerAngle]
    exact le_trans (by norm_num : (0.030251:ℝ) ≤ 0.052066 * 0.58102)
      (mul_le_mul lo h (by norm_num) hu.le)
  have upper : margin U U 0.09068 ≤ 0.030214 := by
    rw [margin, ← mul_sub]
    have h : cos (4*0.09068) - sin (4*0.09068) ≤ 0.58029 := by linarith [upperAngle]
    exact le_trans (mul_le_mul_of_nonneg_left h hu.le) (by linarith)
  have safe : 0 < margin U U 0.09068 := by
    rw [margin, ← mul_sub]
    exact mul_pos hu (by linarith [upperAngle])
  refine ⟨lower,?_,safe,?_,?_⟩
  · rw [margin, ← mul_sub]
    have h : cos (4*0.0905) - sin (4*0.0905) ≤ 0.58121 := by linarith [lowerAngle]
    exact le_trans (mul_le_mul_of_nonneg_left h hu.le) (by linarith)
  · have bound : side U U 0.0905 ≤ 0.067136 := by
      rw [side, ← mul_add]
      have h : sin (4*0.0905) + cos (4*0.0905) ≤ 1.2894 := by linarith [lowerAngle]
      exact le_trans (mul_le_mul_of_nonneg_left h hu.le) (by linarith)
    unfold balance
    linarith only [bound,pow_le_pow_left₀ (by norm_num) lower 3]
  · have bound : 0.067145 ≤ side U U 0.09068 := by
      rw [side, ← mul_add]
      have h : 1.28963 ≤ sin (4*0.09068) + cos (4*0.09068) := by linarith [upperAngle]
      exact le_trans (by norm_num : (0.067145:ℝ) ≤ 0.052066 * 1.28963)
        (mul_le_mul lo h (by norm_num) hu.le)
    unfold balance
    linarith only [bound,pow_le_pow_left₀ safe.le upper 3]

private theorem gap {U J : ℝ} (lo : 0.052066 ≤ U) (hi : U ≤ 0.052067)
    (jp : 0 < J) (jb : J ≤ 0.02716) :
    ¬ Possible U U prior 0.00093 0.01 J := by
  have hu : 0 < U := by linarith
  have hh : (0:ℝ) < 0.00093 := by norm_num
  have hs : (0:ℝ) < 0.01 := by norm_num
  obtain ⟨d,op,_⟩ := solution hu hu.le hh hs
  rw [split hu hu.le hh hs angle.1 op]
  rintro (without | paid)
  · obtain ⟨good,enough⟩ := (price hu hu.le angle.1 hh jp).mp without
    rw [effective,min_eq_left angle.2] at good enough
    have h : margin U U prior ≤ 0.022546 := by
      rw [margin, ← mul_sub]
      have m : cos (4*prior) - sin (4*prior) ≤ 0.433 := by linarith [dial]
      exact le_trans (mul_le_mul_of_nonneg_left m hu.le) (by linarith)
    have bad := mul_le_mul jb (pow_le_pow_left₀ good.le h 2) (sq_nonneg _) (by norm_num)
    linarith only [enough,bad]
  obtain ⟨ml,mh,ok,down,up⟩ := bracket lo hi
  obtain ⟨z,hz,dead⟩ := cutoff hu hu.le
  have mono := increasing hu hu.le hh hz dead 0.01
  have hd := Set.Ioo_subset_Icc_self ((before_cut hu hu.le hz dead).mp op.1)
  have a : (0.0905:ℝ) ∈ Set.Icc 0 z :=
    Set.Ioo_subset_Icc_self ((before_cut hu hu.le hz dead).mp
      ⟨⟨by norm_num,by linarith [pi_gt_d2]⟩,by linarith⟩)
  have b : (0.09068:ℝ) ∈ Set.Icc 0 z :=
    Set.Ioo_subset_Icc_self ((before_cut hu hu.le hz dead).mp
      ⟨⟨by norm_num,by linarith [pi_gt_d2]⟩,ok⟩)
  have dl : 0.0905 < d := (mono.lt_iff_lt a hd).mp (down.trans_eq op.2.symm)
  have dh : d < 0.09068 := (mono.lt_iff_lt hd b).mp (op.2.trans_lt up)
  have md : margin U U d ≤ 0.030262 := le_trans
    (fall hu hu.le ⟨a.1,a.2.trans hz.2⟩ ⟨hd.1,hd.2.trans hz.2⟩ dl).le mh
  have low : 0.02716 ≤ bill U U 0.00093 0.01 d := by
    unfold bill fee
    have pos := op.1.2
    have pd := op.1.1.1
    calc
      (0.02716:ℝ) ≤ 0.01^2/0.09068^2 + 16*0.00093^2/0.030262^2 := by norm_num
      _ ≤ _ := by gcongr
  exact (jb.trans low).not_gt paid

theorem one_zero_one : canRead 0.63 ∧ ¬ canRead 0.75 ∧ canRead 0.86 :=
  ⟨first, gap middle.1.1 middle.1.2 (by linarith [middle.2.1]) middle.2.2, last⟩

theorem disconnected : ¬ Set.OrdConnected {t | canRead t} := by
  intro h
  exact one_zero_one.2.1 (h.out (show (0.63:ℝ) ∈ {t | canRead t} from first)
    (show (0.86:ℝ) ∈ {t | canRead t} from last) (show (0.75:ℝ) ∈ Set.Icc 0.63 0.86 from
      ⟨by norm_num,by norm_num⟩))

#print axioms one_zero_one
#print axioms disconnected
end RingLab.Windows
