import PeakTest

/-! The unique optimum and the strict change in its time. -/
noncomputable section
namespace RingLab.Leak
open Real Set
variable {w x y k l : ℝ}

def Peak (k w x : ℝ) := x ∈ Ioo 0 w ∧ test k w x = 0

theorem at_start (k : ℝ) (hw : 0<w) : 0 < test k w w := by
  simp only [test,intervalIntegral.integral_same,mul_zero,sub_zero]
  exact mul_pos (pow_pos hw _) (f_pos k hw)

theorem exists_peak (hw : 0<w) (hk : 0≤k) : ∃ x, Peak k w x := by
  obtain ⟨t,ht,et⟩ := ChargeClock.interior_peak hw
  have pt := ht.1
  have lt := (lt_min_iff.mp ht.2).2
  have z : test 0 w t=0 := by rw [no_loss pt lt.le,et,mul_zero]
  rcases hk.eq_or_lt with rfl|h
  · exact ⟨t,⟨pt,lt⟩,z⟩
  have neg := advance pt lt h z.le
  have pos := at_start k hw
  have co : ContinuousOn (test k w) (Icc t w) :=
    fun y hy => (test_deriv k (pt.trans_le hy.1) hy.2).continuousAt.continuousWithinAt
  obtain ⟨x,⟨a,b⟩,e⟩ := intermediate_value_Icc lt.le co
    (show (0:ℝ) ∈ Icc _ _ from ⟨neg.le,pos.le⟩)
  exact ⟨x,⟨pt.trans_le a,lt_of_le_of_ne b
    (fun g => (by rw [g] at e;linarith))⟩,e⟩

theorem sides (hk : 0≤k) (p : Peak k w x) (hy : y ∈ Ioc 0 w) :
    (y<x → test k w y<0) ∧ (x<y → 0<test k w y) := by
  obtain ⟨⟨hx,xw⟩,he⟩ := p
  have px : x<9/2 := lt_of_not_ge (fun a => (young k a xw.le).ne he.symm)
  have xs : x ∈ Ioc 0 (min w (9/2)) := ⟨hx,le_min xw.le px.le⟩
  have z : rising k w x = 0 := by rw [rising,he,zero_mul,zero_div]
  have ge : 0<y^9 := pow_pos hy.1 _
  constructor
  · intro h
    have q := increasing hk w (show y ∈ Ioc 0 (min w (9/2))
      from ⟨hy.1,h.le.trans xs.2⟩) xs h
    rw [z,rising,div_lt_iff₀ ge,zero_mul] at q
    exact lt_of_not_ge (fun h => (not_lt_of_ge (mul_nonneg h (exp_pos _).le)) q)
  intro h
  rcases le_total (9/2) y with a|a
  · exact young k a hy.2
  have q := increasing hk w xs ⟨hy.1,le_min hy.2 a⟩ h
  rw [z,rising,lt_div_iff₀ ge,zero_mul] at q
  exact (mul_pos_iff_of_pos_right (exp_pos _)).mp q

theorem best (hk : 0≤k) (p : Peak k w x) (hy : y ∈ Ioc 0 w) (hne : y ≠ x) :
    score k w y < score k w x := by
  have xs : x ∈ Ioc 0 w := ⟨p.1.1,p.1.2.le⟩
  rcases lt_or_gt_of_ne hne with l|l
  · have up : StrictMonoOn (score k w) (Icc y x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc ..) ?_ ?_
      · exact fun t ht => (score_deriv k (hy.1.trans_le ht.1)
          (ht.2.trans xs.2)).continuousAt.continuousWithinAt
      rw [interior_Icc]
      intro t ht
      have a := hy.1.trans ht.1
      have b := ht.2.le.trans xs.2
      rw [(score_deriv k a b).deriv]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity))
        ((sides hk p ⟨a,b⟩).1 ht.2)
    exact up ⟨le_rfl,l.le⟩ ⟨l.le,le_rfl⟩ l
  have down : StrictAntiOn (score k w) (Icc x y) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc ..) ?_ ?_
    · exact fun t ht => (score_deriv k (xs.1.trans_le ht.1)
        (ht.2.trans hy.2)).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro t ht
    have a := xs.1.trans ht.1
    have b := ht.2.le.trans hy.2
    rw [(score_deriv k a b).deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
      ((sides hk p ⟨a,b⟩).2 ht.1)
  exact down ⟨le_rfl,l.le⟩ ⟨l.le,le_rfl⟩ l

theorem unique_best (hw : 0<w) (hk : 0≤k) :
    ∃ x ∈ Ioo 0 w, ∀ y ∈ Ioc 0 w, y ≠ x → score k w y < score k w x := by
  obtain ⟨x,h⟩ := exists_peak hw hk
  exact ⟨x,h.1,fun _ hy ne => best hk h hy ne⟩

def elapsed (w x : ℝ) := 1/x-1/w

theorem earlier (hk : 0≤k) (h : k<l) (p : Peak k w x) (q : Peak l w y) :
    elapsed w y < elapsed w x := by
  have a := advance p.1.1 p.1.2 h p.2.le
  have xy : x<y := by
    rcases lt_trichotomy x y with r|r|r
    · exact r
    · rw [r,q.2] at a;exact (lt_irrefl _ a).elim
    have b := (sides (hk.trans h.le) q ⟨p.1.1,p.1.2.le⟩).2 r
    exact (lt_asymm a b).elim
  unfold elapsed
  rw [sub_lt_sub_iff_right]
  exact one_div_lt_one_div_of_lt p.1.1 xy

end RingLab.Leak
