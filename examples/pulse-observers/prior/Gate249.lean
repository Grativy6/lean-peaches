import NoGift

noncomputable section
namespace Gate249
open ExamplePrice Leaky Tubes Cross

/-- The same outward interval arithmetic as the original split certificate,
    but retain the numerical bounds just before the decisive threshold. -/
def bounds (x y : Box) : Bool :=
  let p := Tubes.raw splitRate A x
  let q := Tubes.raw splitRate B y
  decide (999999529700 ≤ p.l) && decide (p.u ≤ 999999530300) &&
  decide (1000004314400 ≤ q.l) && decide (q.u ≤ 1000004315100)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tight : certify splitRate bounds 248 point point = true := by
  decide +kernel

def smallInput := PaidCut.raw (rate splitRate) a 248
def largeInput := PaidCut.raw (rate splitRate) b 248

theorem input_ranges :
    0.9999995297 ≤ smallInput ∧ smallInput ≤ 0.9999995303 ∧
    1.0000043144 ≤ largeInput ∧ largeInput ≤ 1.0000043151 := by
  have init : atTime splitRate point point 0 := by simp [atTime,holds,bal,point]
  obtain ⟨_,x,y,h,f⟩ := sound tight init
  unfold bounds at h
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  have l : holds (Tubes.raw splitRate A x) smallInput := raw_ok price_a f.1
  have r : holds (Tubes.raw splitRate B y) largeInput := raw_ok price_b f.2
  have a₁ : (999999529700:ℝ) ≤ (Tubes.raw splitRate A x).l := by exact_mod_cast h₁
  have a₂ : ((Tubes.raw splitRate A x).u:ℝ) ≤ 999999530300 := by exact_mod_cast h₂
  have b₁ : (1000004314400:ℝ) ≤ (Tubes.raw splitRate B y).l := by exact_mod_cast h₃
  have b₂ : ((Tubes.raw splitRate B y).u:ℝ) ≤ 1000004315100 := by exact_mod_cast h₄
  have left := a₁.trans l.1
  have right := l.2.trans a₂
  have low := b₁.trans r.1
  have high := r.2.trans b₂
  norm_num only [S,Nat.cast_ofNat] at left right low high
  exact ⟨by linarith only [left], by linarith only [right],
         by linarith only [low], by linarith only [high]⟩

theorem fixed_cost {x y E : ℝ} (lo : 0.9999995297 ≤ x) (up : x ≤ 0.9999995303)
    (h : Meter.Meets noise E x y 1) : 101300 < E := by
  have a : 0 < 1-x := by linarith
  have b : 1-x ≤ 0.0000004703 := by linarith
  have k : noise ≤ E*(1-x)^2 := h.2.2.1
  by_contra! bad
  have p := mul_le_mul bad (pow_le_pow_left₀ a.le b 2) (sq_nonneg _) (by norm_num)
  norm_num [noise,kB] at k
  linarith

theorem gate_cost (E : ℝ) (h : Meter.Meets noise E smallInput largeInput 1) :
    101300 < E := fixed_cost input_ranges.1 input_ranges.2.1 h

theorem variable_cost {x y E : ℝ} (r : 0.9999995297 ≤ x ∧ x ≤ 0.9999995303 ∧
    1.0000043144 ≤ y ∧ y ≤ 1.0000043151) (pos : 0 ≤ E)
    (h : ∃ t : ℝ, Meter.Meets noise E x y t) : 3915 < E := by
  obtain ⟨p,q,u,v⟩ := r
  have gap : 0 < y-x := by linarith only [q,u]
  have t : y-x ≤ 0.0000047854 := by linarith only [p,v]
  have k := (Meter.midpoint (sub_pos.mp gap) pos).mp h
  by_contra! bad
  have c := mul_le_mul bad (pow_le_pow_left₀ gap.le t 2) (sq_nonneg _) (by norm_num)
  norm_num [noise,kB] at k
  linarith only [c,k]

theorem any_threshold (E : ℝ) (pos : 0 ≤ E)
    (h : ∃ t : ℝ, Meter.Meets noise E smallInput largeInput t) : 3915 < E :=
  variable_cost input_ranges pos h

theorem cannot_pay (fee : ℕ → ℝ) :
    ¬ PaidCut.Financed (rate splitRate) (rate splitRate) fee 249 := by
  intro good
  have gate := (good 248 (by decide)).2.2 diverge.2
  have l := gate_cost (fee 248) gate
  have u := PaidCut.fee_bound valid_split good (show 248 ≤ 249 by decide)
  have v := NoGift.cap valid_split (by norm_num [rate,splitRate,S]) (rate splitRate) 248
  exact (show ¬(101300:ℝ)<70 by norm_num)
    (l.trans_le ((good 248 (by decide)).2.1.trans (u.trans v)))

end Gate249
