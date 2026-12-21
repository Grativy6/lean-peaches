import Support

/- The extreme on the last pulse costs no prior savings. Replace any
   competitor's last kick by its most favorable legal one. -/
noncomputable section
namespace Rival
open Ten Basket Support ExamplePrice Gentle Drain
def pressure (v : ℕ → ℝ) :=
  576*early (cap v) + 24*late (cap v) + Support.tail

theorem favorable {v : ℕ → ℝ} (h : legal v) : pressure v ≤ spread (cap v) := by
  unfold pressure spread
  exact add_le_add le_rfl (minimum (h 16).1 (h 16).2)

theorem cheaper {w y : ℝ} (l : w ≤ y) (r : y < halfGap) : bill w ≤ bill y := by
  have p := sub_pos.mpr r
  exact div_le_div_of_nonneg_left Ten.noise_pos.le (sq_pos_of_pos p)
    (pow_le_pow_left₀ p.le (by linarith) 2)

theorem still_funded {v : ℕ → ℝ} (h : reads v) :
    spend v + bill (pressure v) ≤ B 3 := by
  obtain ⟨p,q⟩ := necessary h
  exact (add_le_add le_rfl (cheaper (favorable h.1) p)).trans q

theorem early_bound {v : ℕ → ℝ} (h : legal v) {a : ℝ}
    (p : 0 < a) (u : a ≤ 0.36) :
    rate a * 576 * (A*a-early (cap v)) ≤
      unitPrice * (early (tariff v)-A*cost a) := by
  have term (i j : ℕ) :
      speed^j * (unitPrice * (Support.slope a * (a-cap v i))) ≤
      speed^j * (unitPrice * (cost (v i)-cost a)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (even_huge p (by linarith) (h i).1) Ten.price_pos.le) (pow_nonneg speed_pos.le j)
  unfold rate A early tariff
  linarith only [term 1 15,term 3 13,term 5 11,term 7 9,term 9 7,term 11 5,term 13 3]

theorem late_bound {v : ℕ → ℝ} (h : legal v) {b : ℝ} (p : 0 < b) (u : b ≤ 2) :
    unitPrice * Support.slope b * (D*b-late (cap v)) ≤
      unitPrice * (late (tariff v)-D*cost b) := by
  have term (i j : ℕ) :
      speed^j * (unitPrice * (Support.slope b * (b-cap v i))) ≤
      speed^j * (unitPrice * (cost (v i)-cost b)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (even_huge p u (h i).1) Ten.price_pos.le) (pow_nonneg speed_pos.le j)
  unfold D late tariff
  linarith only [term 14 2,term 15 1]

/-- The two closing groups exchange at rate 24 in marginal sensitivity.
    This identifies their optimal ratio without assuming equal prices. -/
theorem match_slope {a b : ℝ}  (ratio : b^3 = 24*a^3) :
    rate a * 24 = unitPrice * Support.slope b := by
  unfold rate Support.slope
  rw [ratio]
  ring

theorem forbid {v : ℕ → ℝ} (h : reads v) {a b : ℝ}
    (p : 0 < a) (u : a ≤ 0.36) (limit : wave a b ≤ 1500)
    (tight : total a b = B 3)
    (supply : rate a * 24 * (D*b-late (cap v)) ≤
      unitPrice * (late (tariff v)-D*cost b)) :
    wave a b ≤ pressure v := by
  by_contra! lt
  have savings := meter_limit lt limit
  have fee_gap : rate a * (wave a b-pressure v) ≤ spend v-fee a b := by
    unfold wave pressure spend fee
    linarith only [supply,early_bound h.1 p u]
  have high := mul_lt_mul_of_pos_right (steep p u) (sub_pos.mpr lt)
  unfold total at tight
  linarith only [tight,savings,fee_gap,high,still_funded h]

theorem best_final {a b : ℝ} (pa : Support.tail ≤ a) (pb : Support.tail ≤ b)
    (ua : a ≤ 0.36) (ub : b ≤ 2) (ratio : b^3=24*a^3)
    (limit : wave a b ≤ 1500) (tight : total a b = B 3) :
    reads (plan a b) ∧ covers (plan a b) (wave a b) ∧
    ∀ v w, reads v → covers v w → wave a b ≤ w := by
  obtain ⟨c,t⟩ := attainable pa pb (by linarith) ub limit tight
  refine ⟨c,t,?_⟩
  intro v w hv hw
  have posa := tail_pos.trans_le pa
  have posb := tail_pos.trans_le pb
  refine (forbid hv posa ua limit tight ?_).trans
    ((favorable hv.1).trans (must_cover hv.1 hw))
  rw [match_slope ratio]
  exact late_bound hv.1 posb ub

/-- One bound on the ripple of each individual movement. -/
def each (v : ℕ → ℝ) (w : ℝ) := ∀ i, i < 17 → Travel.stroke i = true → v i ≤ w

theorem best_each {a : ℝ} (pa : Support.tail ≤ a) (ua : a ≤ 0.36)
    (limit : wave a a ≤ 1500) (tight : total a a = B 3) :
    reads (plan a a) ∧ each (plan a a) a ∧
    ∀ v w, reads v → each v w → a ≤ w := by
  have x : a ≤ 2 := by linarith
  refine ⟨(attainable pa pa x x limit tight).1,?_,?_⟩
  · intro i _ _
    unfold plan
    split
    · exact pa
    · simp
  intro v w hv hw
  by_contra! bad
  have lt (i : ℕ) (h : i < 17) (p : Travel.stroke i = true) : cap v i < a :=
    lt_of_le_of_lt ((min_le_left _ _).trans (hw i h p)) bad
  have lateGap : late (cap v) < D*a := by
    unfold D late
    have q := speed_pos
    have f := mul_lt_mul_of_pos_left (lt 14 (by decide) (by decide)) (pow_pos q 2)
    have g := mul_lt_mul_of_pos_left (lt 15 (by decide) (by decide)) q
    linarith only [f,g]
  have earlyGap : early (cap v) ≤ A*a := by
    have q := speed_pos
    have one (i j : ℕ) (h : i < 17) (p : Travel.stroke i = true) :=
      mul_le_mul_of_nonneg_left (lt i h p).le (pow_nonneg q.le j)
    unfold A early
    linarith only [one 1 15 (by decide) (by decide),one 3 13 (by decide) (by decide),
      one 5 11 (by decide) (by decide),one 7 9 (by decide) (by decide),
      one 9 7 (by decide) (by decide),one 11 5 (by decide) (by decide),
      one 13 3 (by decide) (by decide)]
  have p := tail_pos.trans_le pa
  have s : rate a * 24 ≤ unitPrice * Support.slope a := by
    unfold rate
    have t : 0 ≤ unitPrice * Support.slope a := mul_nonneg Ten.price_pos.le (by unfold Support.slope; positivity)
    linarith
  have u := forbid hv p ua limit tight
    ((mul_le_mul_of_nonneg_right s (sub_nonneg.mpr lateGap.le)).trans (late_bound hv.1 p x))
  unfold wave pressure at u
  linarith only [u,lateGap,earlyGap]

end Rival
