import Enclose

/- Restrict to the region swept out between the two previously verified
   endpoints. Smaller splash radii cost more after paying for the read. -/
noncomputable section
namespace Change
open Support Ten Enclose ExamplePrice Gentle Set

def earlyOK (a : ℝ) := Support.tail ≤ a ∧ a ≤ 0.36
def lateOK (b : ℝ) := Support.tail ≤ b ∧ b ≤ 1

theorem ap : 0 < A := by linarith [weights.1]
theorem dp : 0 < D := by linarith [weights.2.2.1]

theorem bounded {a b : ℝ} (u : earlyOK a) (v : lateOK b) : wave a b ≤ 1500 :=
  small_wave (tail_pos.le.trans u.1) (tail_pos.le.trans v.1) u.2 v.2

theorem positive {a b : ℝ} (u : earlyOK a) (v : lateOK b) :
    0 < halfGap - wave a b := by linarith [bounded u v,heat_bounds.1]

theorem early_drop {x y b : ℝ} (x0 : 0 < x) (lt : x < y)
    (hy : earlyOK y) (hb : lateOK b) : total y b < total x b := by
  have w : wave x b < wave y b := by
    unfold wave
    linarith only [mul_lt_mul_of_pos_left lt ap]
  have q := meter_limit w (bounded hy hb)
  have p := tail_pos.trans_le hy.1
  have f := line p x0
  have s := mul_le_mul_of_nonneg_left f (mul_pos Ten.price_pos ap).le
  have k := mul_le_mul_of_nonneg_right (steep p hy.2).le
    (mul_nonneg ap.le (sub_nonneg.mpr lt.le))
  unfold rate at k
  unfold wave at q
  unfold total fee wave
  linarith only [q,s,k]

theorem late_steep {b : ℝ} (p : 0 < b) (u : b ≤ 1) :
    0.000007*24 < unitPrice * Support.slope b := by
  have h := pow_le_pow_left₀ p.le u 3
  unfold Support.slope
  field_simp
  linarith [Leaky.currency.1]

theorem late_drop {x y a : ℝ} (x0 : 0 < x) (lt : x < y)
    (ha : earlyOK a) (hy : lateOK y) : total a y < total a x := by
  have w : wave a x < wave a y := by
    unfold wave
    linarith only [mul_lt_mul_of_pos_left lt dp]
  have q := meter_limit w (bounded ha hy)
  have p := tail_pos.trans_le hy.1
  have s := mul_le_mul_of_nonneg_left (line p x0) (mul_pos Ten.price_pos dp).le
  have k := mul_le_mul_of_nonneg_right (late_steep p hy.2).le
    (mul_nonneg dp.le (sub_nonneg.mpr lt.le))
  unfold wave at q
  unfold total fee wave
  linarith only [q,s,k]

theorem unique {a x b : ℝ} (ha : earlyOK a) (hx : earlyOK x)
    (hb : lateOK b) (eq : total a b = total x b) : a = x := by
  rcases lt_trichotomy a x with lt|h|gt
  · exact False.elim ((early_drop (tail_pos.trans_le ha.1) lt hx hb).ne eq.symm)
  · exact h
  · exact False.elim ((early_drop (tail_pos.trans_le hx.1) gt ha hb).ne eq)

theorem root {p e q b : ℝ} (hp : earlyOK p) (he : earlyOK e)
    (pe : p ≤ e) (eb : e ≤ b) (bq : b ≤ q) (hq : lateOK q)
    (lower : total p q = B 3) (upper : total e e = B 3) :
    ∃ a, (p ≤ a ∧ a ≤ e) ∧ total a b = B 3 := by
  have hb : lateOK b := ⟨he.1.trans eb,bq.trans hq.2⟩
  have left : B 3 ≤ total p b := by
    rcases bq.eq_or_lt with h|h
    · rw [h,lower]
    exact lower.ge.trans (late_drop (tail_pos.trans_le hb.1) h hp hq).le
  have right : total e b ≤ B 3 := by
    rcases eb.eq_or_lt with h|h
    · rw [← h,upper]
    exact (late_drop (tail_pos.trans_le he.1) h he hb).le.trans upper.le
  have cont : ContinuousOn (fun a => total a b) (Icc p e) := by
    intro a ha
    have H : earlyOK a := ⟨hp.1.trans ha.1,ha.2.trans he.2⟩
    have a0 := tail_pos.trans_le H.1
    have b0 := tail_pos.trans_le hb.1
    have gap := positive H hb
    apply ContinuousAt.continuousWithinAt
    unfold total fee bill cost wave
    unfold wave at gap
    fun_prop (disch := positivity)
  exact intermediate_value_Icc' pe cont (show B 3 ∈ Icc _ _ from ⟨right,left⟩)

end Change
