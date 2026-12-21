import Tolerance

/- Keep the previous pulse-17 account. First test any relationship
   between closing energy and the worst permissible residual. -/
noncomputable section
namespace Gentle
open Reading Reset Meet Edges Leaky ExamplePrice Flow

def K : ℝ := weight false
def B (o : ℝ) := wallet o 0

/-- Nonnegative motion prices are in units per actual movement.
    The read uses one common mark for all signed disturbances. -/
def readable (m o c d : ℝ) :=
  ∃ E t, 0 < E ∧ Reset.fixed false 0 o c E ∧ works m d E t

theorem price_pos : 0 < K := weight_pos false
theorem quiet_pos : 0 < bestBill := by linarith [Price.prices.2.2.1]
theorem span_pos : 0 < right-left := sub_pos.mpr (spans.1.trans spans.2)
theorem radius_pos {m : ℝ} (hm : allowed m) : 0 < radius m :=
  div_pos span_pos (add_pos (Flow.pos hm).1 (Flow.pos hm).2)

theorem linear (o c : ℝ) : wallet o c = B o - K*c := by
  rw [B,K,Reading.total,Reading.total]
  ring

theorem battery (o c : ℝ) (fit : o+c ≤ 68) :
    0 < wallet o c := by
  have k := weight_pos false
  obtain ⟨p,q,l,u⟩ := Price.factors
  rw [Reading.total]
  linarith [mul_le_mul_of_nonneg_right fit k.le]

theorem gap {m : ℝ} (hm : allowed m) (d : ℝ) :
    upper m d-lower m d = (right-left)*(1-d/radius m) := by
  have g := span_pos
  have k := add_pos (Flow.pos hm).1 (Flow.pos hm).2
  unfold upper lower radius
  field_simp
  ring

theorem meter {m d E : ℝ} (hm : allowed m) (hd : 0 ≤ d) (he : 0 < E) :
    (∃ t, works m d E t) ↔
      d < radius m ∧ bestBill ≤ E*(1-d/radius m)^2 := by
  have caseEq : (∃ t, works m d E t) ↔
      ∃ t, Meter.Meets noise E (lower m d) (upper m d) t := by
    simp only [Reading.worst hm hd he]
  rw [caseEq]
  by_cases small : d < radius m
  · have p := (Meet.distinct hm).mpr small
    rw [Meter.midpoint p he.le,gap hm,mul_pow,bestBill,Meter.energy,
      div_le_iff₀ (sq_pos_of_pos span_pos),and_iff_right small]
    ring_nf
  · exact iff_of_false
      (fun ⟨_,h⟩ => small ((Meet.distinct hm).mp (h.1.trans h.2.1)))
      (fun h => small h.1)

/-- This test does not require a particular cost law or monotonicity. -/
theorem frontier {m o c d : ℝ} (hm : allowed m) (ho : 0 ≤ o)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    readable m o c d ↔ o+c ≤ 68 ∧ d < radius m ∧
      bestBill ≤ (B o - K*c)*(1-d/radius m)^2 := by
  rw [← linear]
  by_cases fit : o+c ≤ 68
  · have p := battery o c fit
    rw [and_iff_right fit,← meter hm hd p,Reading.best_iff hm hd p]
    exact funded_iff hm hd ho hc fit p
  · refine iff_of_false ?_ (fun h => fit h.1)
    rintro ⟨E,t,_,j,_⟩
    have h := (Reset.fixed_iff false ho hc).mp j
    exact fit (h.trans ((min_le_left _ _).trans (by norm_num)))

theorem bill_iff {m o c d : ℝ} (hm : allowed m) (ho : 0 ≤ o)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    readable m o c d ↔ o+c ≤ 68 ∧ d < radius m ∧
      K*c + bestBill/(1-d/radius m)^2 ≤ B o := by
  rw [frontier hm ho hc hd]
  by_cases small : d < radius m
  · have p : 0 < 1-d/radius m := sub_pos.mpr ((div_lt_one (radius_pos hm)).mpr small)
    rw [← div_le_iff₀ (sq_pos_of_pos p),le_sub_iff_add_le']
  · simp [small]

theorem paid_drops {m o c d : ℝ} (hm : allowed m) (ho : 0 ≤ o)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : readable m o c d) :
    K*c + bestBill ≤ B o := by
  obtain ⟨_,u,v⟩ := (frontier hm ho hc hd).mp h
  have p : 0 ≤ 1-d/radius m := sub_nonneg.mpr ((div_le_one (radius_pos hm)).mpr u.le)
  have q := sub_le_self (1:ℝ) (div_nonneg hd (radius_pos hm).le)
  have w : 0 < B o - K*c :=
    pos_of_mul_pos_left (quiet_pos.trans_le v) (sq_nonneg _)
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p q 2) w.le
  linarith

theorem base_bounds : 0.63070126610 < B 3 ∧ B 3 < 0.63070126612 ∧
    0.00535374810145 < K ∧ K < 0.00535374810148 := by
  obtain ⟨p,q,l,u⟩ := Price.factors
  rw [B,Reading.total]
  exact ⟨by linarith,by linarith,l,u⟩

theorem opening_three {m c d : ℝ} (hm : allowed m) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    readable m 3 c d ↔ d < radius m ∧ K*c + bestBill/(1-d/radius m)^2 ≤ B 3 := by
  rw [bill_iff hm (by norm_num) hc hd]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have p : 0 < 1-d/radius m := sub_pos.mpr ((div_lt_one (radius_pos hm)).mpr h.1)
  have q := sub_le_self (1:ℝ) (div_nonneg hd (radius_pos hm).le)
  have cost : bestBill ≤ bestBill/(1-d/radius m)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos p)]
    simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le q 2) quiet_pos.le
  linarith [h.2,base_bounds.2.1,Price.prices.2.2.1,
    mul_le_mul_of_nonneg_right base_bounds.2.2.1.le hc]

end Gentle
