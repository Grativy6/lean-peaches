import Hill

noncomputable section
namespace Window
open Set Hill Gentle Edges Flow Meet

/-- The normalized closing price is k^2/x^2 with
    k = one-unit amplitude / collision radius. -/
def load (k : ℝ) := K*k^2
def charge (k x : ℝ) := k^2/x^2
def ratio (k c : ℝ) := k/Real.sqrt c

theorem cost_pos {k x : ℝ} (hk : 0 < k) (hx : 0 < x) : 0 < charge k x := by
  unfold charge
  positivity

theorem in_units {k c : ℝ} (hk : 0 < k) (hc : 0 < c) : charge k (ratio k c) = c := by
  unfold charge ratio
  rw [div_pow,Real.sq_sqrt hc.le]
  field_simp

theorem price_falls {k x y : ℝ} (hk : 0 < k) (hx : 0 < x) (h : x < y) :
    charge k y < charge k x := by
  unfold charge
  exact div_lt_div_of_pos_left (sq_pos_of_pos hk) (sq_pos_of_pos hx)
    (pow_lt_pow_left₀ h hx.le (by decide))

theorem fit_iff {m k x : ℝ} (hm : allowed m) (hk : 0 < k) (hx : 0 < x) :
    readable m 3 (charge k x) (radius m*x) ↔ fits (load k) x := by
  have rp := radius_pos hm
  have cp := cost_pos hk hx
  rw [opening_three hm cp.le (mul_pos rp hx).le,mul_div_cancel_left₀ _ rp.ne',
    mul_lt_iff_lt_one_right rp,fits,and_iff_right hx,load,room,charge,
    ← mul_div_assoc,← le_sub_iff_add_le,div_le_iff₀ (sq_pos_of_pos hx),mul_comm (_ - _) (x^2)]

theorem translates {m k c : ℝ} (hm : allowed m) (hk : 0 < k) (hc : 0 < c) :
    readable m 3 c (radius m*k/Real.sqrt c) ↔ fits (load k) (ratio k c) := by
  have h : 0 < ratio k c := div_pos hk (Real.sqrt_pos.mpr hc)
  rw [← fit_iff hm hk h,in_units hk hc,ratio,← mul_div_assoc]

theorem possible {P : ℝ} : (∃ x, fits P x) ↔ P ≤ B 3 * pivot^3 := by
  rw [← value]
  constructor
  · rintro ⟨x,x0,x1,h⟩
    by_cases eq : x = pivot
    · rwa [← eq]
    exact h.trans (strict_peak x0 x1 eq).le
  · exact fun p => ⟨pivot,peak.1,peak.2,p⟩

theorem at_limit {x : ℝ} : fits (B 3 * pivot^3) x ↔ x = pivot := by
  rw [← value]
  constructor
  · rintro ⟨x0,x1,p⟩
    by_contra h
    exact (strict_peak x0 x1 h).not_ge p
  · rintro rfl;exact ⟨peak.1,peak.2,le_rfl⟩

theorem both_ends {P l r : ℝ} (lp : 0 < l) (pl : l ≤ pivot)
    (pr : pivot ≤ r) (one : r < 1) (a : room l = P) (b : room r = P) (x : ℝ) :
    fits P x ↔ l ≤ x ∧ x ≤ r := by
  constructor
  · rintro ⟨xp,x1,h⟩
    constructor
    · by_contra! bad
      exact (before xp bad pl).not_ge (a.le.trans h)
    · by_contra! bad
      exact (after pr bad x1).not_ge (b.le.trans h)
  · rintro ⟨lo,hi⟩
    refine ⟨lp.trans_le lo,hi.trans_lt one,?_⟩
    rcases le_total x pivot with left|right
    · rcases lo.eq_or_lt with eq|lt
      · rw [← eq,a]
      · exact a.ge.trans (before lp lt left).le
    · rcases hi.eq_or_lt with eq|lt
      · rw [eq,b]
      · exact b.ge.trans (after right lt one).le

theorem bounded {P : ℝ} (pos : 0 < P) (ok : P ≤ room pivot) :
    ∃ l r, 0 < l ∧ l ≤ pivot ∧ pivot ≤ r ∧ r < 1 ∧
      room l = P ∧ room r = P ∧ ∀ x, fits P x ↔ l ≤ x ∧ x ≤ r := by
  have bottom : room 0 < P := by simpa [room] using pos
  have far : room (1/2) < P := by
    have q : room (1/2) < 0 := by
      unfold room
      norm_num
      linarith [base_bounds.2.1,Price.prices.2.2.1]
    exact q.trans pos
  have v : pivot ≤ 1/2 := by linarith [pivot_bounds.2]
  obtain ⟨l,hl,a⟩ := intermediate_value_Icc peak.1.le (continuous peak.2)
    (show P ∈ Icc _ _ from ⟨bottom.le,ok⟩)
  obtain ⟨r,hr,b⟩ := intermediate_value_Icc' v (continuous (by norm_num : (1:ℝ)/2 < 1))
    (show P ∈ Icc _ _ from ⟨far.le,ok⟩)
  have p : 0 < l := lt_of_le_of_ne hl.1 (by intro eq;rw [eq,a] at bottom;exact (lt_irrefl _) bottom)
  have q : r < 1 := hr.2.trans_lt (by norm_num)
  exact ⟨l,r,p,hl.2,hr.1,q,a,b,both_ends p hl.2 hr.1 q a b⟩

/-- Actual price endpoints in increasing order. The gentlest
    guarantee is attained at the more expensive end. -/
theorem interval {m k l r : ℝ} (hm : allowed m) (hk : 0 < k)
    (lp : 0 < l) (rp : 0 < r) (band : ∀ x, fits (load k) x ↔ l ≤ x ∧ x ≤ r)
    (c : ℝ) (cp : 0 < c) :
    readable m 3 c (radius m*k/Real.sqrt c) ↔ charge k r ≤ c ∧ c ≤ charge k l := by
  have p : 0 < ratio k c := div_pos hk (Real.sqrt_pos.mpr cp)
  have t := in_units hk cp
  rw [translates hm hk cp,band]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · rcases b.eq_or_lt with eq|lt
      · rw [← eq,t]
      · exact (price_falls hk p lt).le.trans t.le
    · rcases a.eq_or_lt with eq|lt
      · rw [eq,t]
      · exact t.ge.trans (price_falls hk lp lt).le
  · rintro ⟨a,b⟩
    constructor
    · by_contra! bad
      exact (price_falls hk p bad).not_ge (t.le.trans b)
    · by_contra! bad
      exact (price_falls hk rp bad).not_ge (a.trans t.ge)

end Window
