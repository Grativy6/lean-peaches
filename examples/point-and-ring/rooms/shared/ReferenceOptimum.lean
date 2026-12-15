import Alignment

/-! There is a unique best *paid* angle allowance. An existing
orientation bound may make it preferable to skip calibration altogether. -/
noncomputable section
namespace RingLab.Reference
open Real Set RingLab.Frame
variable {V W d h σ B x y z : ℝ}

def OpenAngle (V W d : ℝ) := d ∈ Ioo 0 (π/8) ∧ 0<margin V W d
def Opt (V W h σ d : ℝ) := OpenAngle V W d ∧ balance V W h σ d = 0

theorem before_cut (hv : 0<V) (hw : 0≤W) (hz : z ∈ Ioc 0 (π/8))
    (dead : margin V W z = 0) : OpenAngle V W d ↔ d ∈ Ioo 0 z := by
  constructor
  · rintro ⟨⟨a,b⟩,pos⟩
    exact ⟨a,((fall hv hw).lt_iff_gt ⟨hz.1.le,hz.2⟩ ⟨a.le,b.le⟩).mp (dead.trans_lt pos)⟩
  intro ok
  have u := ok.2.trans_le hz.2
  exact ⟨⟨ok.1,u⟩,dead.symm.trans_lt
    (fall hv hw ⟨ok.1.le,u.le⟩ ⟨hz.1.le,hz.2⟩ ok.2)⟩

theorem increasing (hv : 0<V) (hw : 0≤W) (hh : 0<h)
    (hz : z ∈ Ioc 0 (π/8)) (dead : margin V W z = 0) (σ : ℝ) :
    StrictMonoOn (balance V W h σ) (Icc 0 z) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun y _ => (balance_deriv V W h σ y).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  intro y hy
  obtain ⟨⟨p,q⟩,pos⟩ := (before_cut hv hw hz dead).mpr hy
  have := live hv hw p q.le
  rw [(balance_deriv ..).deriv]
  positivity

theorem solution (hv : 0<V) (hw : 0≤W) (hh : 0<h) (hs : 0<σ) :
    ∃! d, Opt V W h σ d := by
  obtain ⟨z,hz,dead⟩ := cutoff hv hw
  have lo : balance V W h σ 0 < 0 := by
    simp only [balance,margin,mul_zero,zero_pow (by decide : (3:ℕ) ≠ 0),cos_zero,sin_zero,
      mul_one,sub_zero,zero_mul,zero_sub]
    exact neg_neg_of_pos (by positivity)
  have hi : 0<balance V W h σ z := by
    have := live hv hw hz.1 hz.2
    have p := hz.1
    rw [balance,dead,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,sub_zero]
    positivity
  have co : ContinuousOn (balance V W h σ) (Icc 0 z) :=
    fun t _ => (balance_deriv V W h σ t).continuousAt.continuousWithinAt
  obtain ⟨d,⟨a,b⟩,e⟩ := intermediate_value_Icc hz.1.le co
    (show (0:ℝ) ∈ Icc _ _ from ⟨lo.le,hi.le⟩)
  have good : d ∈ Ioo 0 z :=
    ⟨lt_of_le_of_ne a (by rintro rfl;linarith),lt_of_le_of_ne b (by rintro rfl;linarith)⟩
  refine ⟨d,⟨(before_cut hv hw hz dead).mpr good,e⟩,?_⟩
  intro w win
  exact (increasing hv hw hh hz dead σ).injOn
    (Ioo_subset_Icc_self ((before_cut hv hw hz dead).mp win.1)) ⟨a,b⟩ (win.2.trans e.symm)

theorem minimal (hv : 0<V) (hw : 0≤W) (hh : 0<h)
    (op : Opt V W h σ d) (ok : OpenAngle V W x) (ne : x ≠ d) :
    bill V W h σ d < bill V W h σ x := by
  obtain ⟨z,hz,dead⟩ := cutoff hv hw
  have hd := (before_cut hv hw hz dead).mp op.1
  have hx := (before_cut hv hw hz dead).mp ok
  have inc := increasing hv hw hh hz dead σ
  have diff {y : ℝ} (hy : y ∈ Ioo 0 z) :=
    bill_deriv h σ hy.1 ((before_cut hv hw hz dead).mpr hy).2
  rcases lt_or_gt_of_ne ne with left|right
  · have down : StrictAntiOn (bill V W h σ) (Icc x d) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc ..) ?_ ?_
      · exact fun t ht => (diff ⟨hx.1.trans_le ht.1,ht.2.trans_lt hd.2⟩).continuousAt.continuousWithinAt
      rw [interior_Icc]
      intro y hy
      have yi : y ∈ Ioo 0 z := ⟨hx.1.trans hy.1,hy.2.trans hd.2⟩
      have p := (before_cut hv hw hz dead).mpr yi
      have a := inc (Ioo_subset_Icc_self yi) (Ioo_subset_Icc_self hd) hy.2
      rw [op.2] at a
      rw [(diff yi).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos a)
        (mul_pos (pow_pos yi.1 _) (pow_pos p.2 _))
    exact down ⟨le_rfl,left.le⟩ ⟨left.le,le_rfl⟩ left
  have up : StrictMonoOn (bill V W h σ) (Icc d x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..) ?_ ?_
    · exact fun t ht => (diff ⟨hd.1.trans_le ht.1,ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro y hy
    have yi : y ∈ Ioo 0 z := ⟨hd.1.trans hy.1,hy.2.trans hx.2⟩
    have p := (before_cut hv hw hz dead).mpr yi
    have a := inc (Ioo_subset_Icc_self hd) (Ioo_subset_Icc_self yi) hy.1
    rw [op.2] at a
    rw [(diff yi).deriv]
    exact div_pos (mul_pos two_pos a) (mul_pos (pow_pos yi.1 _) (pow_pos p.2 _))
  exact up ⟨le_rfl,right.le⟩ ⟨right.le,le_rfl⟩ right

end RingLab.Reference
