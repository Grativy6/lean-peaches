import Change

/- The bound is imposed on all ten real movements, not just on a
   two-group family of candidate plans. -/
noncomputable section
namespace Ceiling
open Ten Basket Support Rival Change Gentle ExamplePrice Drain

def Possible (h W : ℝ) :=
  ∃ v, reads v ∧ each v h ∧ covers v W

def Best (h W : ℝ) := Possible h W ∧ ∀ z, Possible h z → W ≤ z

theorem each_mono {v : ℕ → ℝ} {h k : ℝ} (e : each v h) (le : h ≤ k) :
    each v k := fun i hi on => (e i hi on).trans le

theorem relax {h k W : ℝ} (p : Possible h W) (le : h ≤ k) : Possible k W := by
  obtain ⟨v,hv,localCap,q⟩ := p
  exact ⟨v,hv,each_mono localCap le,q⟩

theorem bound_plan {a b : ℝ} (p : earlyOK a) (k : a ≤ b) :
    each (plan a b) b := by
  intro i _ _
  unfold plan
  split
  · exact p.1.trans k
  · split
    · exact le_rfl
    · exact k

theorem late_gap {v : ℕ → ℝ} {b : ℝ} (ev : each v b) :
    late (cap v) ≤ D*b := by
  have u : cap v 14 ≤ b := (min_le_left _ _).trans (ev 14 (by decide) (by decide))
  have z : cap v 15 ≤ b := (min_le_left _ _).trans (ev 15 (by decide) (by decide))
  unfold D late
  linarith only [mul_le_mul_of_nonneg_left u (pow_nonneg speed_pos.le 2),
    mul_le_mul_of_nonneg_left z speed_pos.le]

theorem late_strict {a b : ℝ} (ha : earlyOK a) (hb : lateOK b)
    (r : b^3 < 24*a^3) : rate a * 24 < unitPrice * Support.slope b := by
  have pa := tail_pos.trans_le ha.1
  have pb := tail_pos.trans_le hb.1
  have pu := Ten.price_pos
  unfold rate Support.slope
  field_simp
  linarith

theorem compare {a b : ℝ} (ha : earlyOK a) (hb : lateOK b)
    (r : b^3 ≤ 24*a^3) (tight : total a b = B 3)
    {v : ℕ → ℝ} (hv : reads v) (ev : each v b) :
    wave a b ≤ pressure v := by
  have d : rate a * 24 ≤ unitPrice * Support.slope b := by
    rcases r.eq_or_lt with eq|lt
    · exact (match_slope eq).le
    · exact (late_strict ha hb lt).le
  exact forbid hv (tail_pos.trans_le ha.1) ha.2 (bounded ha hb) tight
    ((mul_le_mul_of_nonneg_right d (sub_nonneg.mpr (late_gap ev))).trans
      (late_bound hv.1 (tail_pos.trans_le hb.1) (by linarith [hb.2])))

theorem optimal {a b : ℝ} (ha : earlyOK a) (hb : lateOK b)
    (k : a ≤ b) (r : b^3 ≤ 24*a^3) (tight : total a b = B 3) :
    Best b (wave a b) := by
  obtain ⟨hv,cov⟩ := attainable ha.1 hb.1 (by linarith [ha.2])
    (by linarith [hb.2]) (bounded ha hb) tight
  refine ⟨⟨_,hv,bound_plan ha k,cov⟩,?_⟩
  rintro z ⟨v,p,e,c⟩
  exact (compare ha hb r tight p e).trans ((favorable p.1).trans (must_cover p.1 c))

/-- While the cap is active, the late pair must actually use it.
    It is not just an optional feature of the proposed witness. -/
theorem binding {a b : ℝ} (ha : earlyOK a) (hb : lateOK b)
    (r : b^3 < 24*a^3) (tight : total a b = B 3)
    {v : ℕ → ℝ} (hv : reads v) (ev : each v b) (cv : covers v (wave a b)) :
    v 14 = b ∧ v 15 = b ∧ v 16 = Support.tail := by
  have p := compare ha hb r.le tight hv ev
  have z := (favorable hv.1).trans (must_cover hv.1 cv)
  have eq : pressure v = wave a b := le_antisymm z p
  have tailEq : v 16 = Support.tail := by
    have up := ev 16 (by decide) (by decide)
    have s := must_cover hv.1 cv
    have t : cap v 16 = v 16 := min_eq_left (by linarith [hb.2])
    unfold spread at s
    unfold pressure at eq
    have l := minimum (hv.1 16).1 (hv.1 16).2
    change Support.tail ≤ cap v 16 at l
    linarith only [l,s,t,eq]
  have g : late (cap v) = D*b := by
    by_contra ne
    have lt := lt_of_le_of_ne (late_gap ev) ne
    have k := (mul_lt_mul_of_pos_right (late_strict ha hb r) (sub_pos.mpr lt)).trans_le
      (late_bound hv.1 (tail_pos.trans_le hb.1) (by linarith [hb.2]))
    have lower : rate a * (wave a b-pressure v) < spend v-fee a b := by
      unfold wave pressure spend fee
      linarith only [k,early_bound hv.1 (tail_pos.trans_le ha.1) ha.2]
    rw [eq,sub_self,mul_zero] at lower
    have s := still_funded hv
    rw [eq] at s
    unfold total at tight
    linarith only [s,tight,lower]
  have x := ev 14 (by decide) (by decide)
  have y := ev 15 (by decide) (by decide)
  have h : cap v 14 = v 14 := min_eq_left (by linarith [hb.2])
  have j : cap v 15 = v 15 := min_eq_left (by linarith [hb.2])
  unfold D late at g
  rw [h,j] at g
  have l := pow_pos speed_pos 2
  refine ⟨le_antisymm x (le_of_not_gt ?_),le_antisymm y (le_of_not_gt ?_),tailEq⟩
  · intro lt
    linarith only [g,mul_lt_mul_of_pos_left lt l,mul_le_mul_of_nonneg_left y speed_pos.le]
  · intro lt
    linarith only [g,mul_lt_mul_of_pos_left lt speed_pos,mul_le_mul_of_nonneg_left x l.le]

end Ceiling
