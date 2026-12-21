import Reading

noncomputable section
namespace Tolerance
open Reading Meet Edges Leaky ExamplePrice Flow

theorem sign_ok : allowed 1 := by norm_num [allowed]
theorem splash_ok : allowed 0 := by norm_num [allowed]

theorem multiplier : 4059.58212836 < up 1 ∧ up 1 < 4059.58212837 ∧ down 1 = up 1 := by
  obtain ⟨_,_,_,_,a,b⟩ := sizes
  simp only [up,down,one_mul]
  exact ⟨a,b,add_comm _ _⟩

theorem collision_bounds :
    0.0000000471946202 < radius 1 ∧ radius 1 < 0.0000000471946204 ∧
    0.0000000943892404 < radius 0 ∧ radius 0 < 0.0000000943892408 := by
  have p := add_pos (Flow.pos sign_ok).1 (Flow.pos sign_ok).2
  obtain ⟨l,u,r,v⟩ := Price.levels
  obtain ⟨a,b,c⟩ := multiplier
  have h : 0.0000000471946202 < radius 1 ∧ radius 1 < 0.0000000471946204 := by
    rw [radius,lt_div_iff₀ p,div_lt_iff₀ p]
    constructor <;> linarith
  rw [Meet.double]
  exact ⟨h.1,h.2,by linarith [h.1],by linarith [h.2]⟩

theorem sqrt_box {E l u : ℝ} (ep : 0 < E) (up : 0 < u)
    (low : E*l^2 < noise) (high : noise < E*u^2) :
    l < margin E ∧ margin E < u := by
  have sq : margin E ^ 2 = noise/E :=
    Real.sq_sqrt (div_nonneg (by linarith [currency.2.2.1]) ep.le)
  rw [mul_comm E,← lt_div_iff₀ ep,← sq] at low
  rw [mul_comm E,← div_lt_iff₀ ep,← sq] at high
  constructor <;> nlinarith [guard_pos ep]

theorem nominal_margin :
    0.00018862838612 < margin 0.63 ∧ margin 0.63 < 0.00018862838613 := by
  apply sqrt_box <;> norm_num [noise,kB]

theorem three_wallet : 0.614640021805 < wallet 3 3 ∧ wallet 3 3 < 0.614640021807 := by
  obtain ⟨p,q,s,t⟩ := Price.factors
  rw [total]
  constructor <;> linarith

theorem three_margin :
    0.00019097077296 < margin (wallet 3 3) ∧ margin (wallet 3 3) < 0.00019097077298 := by
  obtain ⟨a,b⟩ := three_wallet
  apply sqrt_box <;> norm_num [noise,kB] <;> linarith

theorem original :
    0.000000000729562 < fixedCap 1 0.63 oldMark ∧
    fixedCap 1 0.63 oldMark < 0.000000000729563 ∧
    0.000000000729644 < bestCap 1 0.63 ∧
    bestCap 1 0.63 < 0.000000000729645 := by
  obtain ⟨l,u,r,v⟩ := Price.levels
  obtain ⟨a,b,c⟩ := multiplier
  obtain ⟨s,t⟩ := nominal_margin
  obtain ⟨p,q⟩ := Flow.pos sign_ok
  rw [fixedCap,lt_min_iff,lt_div_iff₀ p,lt_div_iff₀ q,min_lt_iff,div_lt_iff₀ p,div_lt_iff₀ q,
    bestCap,lt_div_iff₀ (add_pos p q),div_lt_iff₀ (add_pos p q),oldMark]
  exact ⟨⟨by linarith,by linarith⟩,Or.inr (by linarith),by linarith,by linarith⟩

theorem three_each :
    0.000000000152560 < fixedCap 1 (wallet 3 3) oldMark ∧
    fixedCap 1 (wallet 3 3) oldMark < 0.000000000152561 ∧
    0.000000000152642 < bestCap 1 (wallet 3 3) ∧
    bestCap 1 (wallet 3 3) < 0.000000000152643 := by
  obtain ⟨l,u,r,v⟩ := Price.levels
  obtain ⟨a,b,c⟩ := multiplier
  obtain ⟨s,t⟩ := three_margin
  obtain ⟨p,q⟩ := Flow.pos sign_ok
  rw [fixedCap,lt_min_iff,lt_div_iff₀ p,lt_div_iff₀ q,min_lt_iff,div_lt_iff₀ p,div_lt_iff₀ q,
    bestCap,lt_div_iff₀ (add_pos p q),div_lt_iff₀ (add_pos p q),oldMark]
  exact ⟨⟨by linarith,by linarith⟩,Or.inr (by linarith),by linarith,by linarith⟩

theorem funded_three {d : ℝ} (hd : 0 ≤ d) :
    (∃ E t, 0 < E ∧ Reset.fixed false 0 3 3 E ∧ works 1 d E t) ↔
      d ≤ bestCap 1 (wallet 3 3) :=
  funded_iff sign_ok hd (by norm_num) (by norm_num) (by norm_num)
    (by linarith [three_wallet.1])

theorem exact_quiet_price : margin bestBill = (right-left)/2 := by
  have gap : 0 < right-left := sub_pos.mpr (spans.1.trans spans.2)
  have n : 0 < noise := by linarith [currency.2.2.1]
  have eq : noise/bestBill = ((right-left)/2)^2 := by
    unfold bestBill Meter.energy
    field_simp
    norm_num
  rw [margin,eq,Real.sqrt_sq (by positivity)]

theorem no_slack (m : ℝ) : bestCap m bestBill = 0 := by
  rw [bestCap,exact_quiet_price,show right-left-2*((right-left)/2) = 0 by ring,zero_div]

/-- At the old maximum tariff there is no saved slack beyond bestBill. -/
theorem spent_all :
    let cost := Reset.limit false 0 bestBill / 2
    wallet cost cost = bestBill := by
  have h := Caps.optimized.1.2
  have k : Reset.limit false 0 bestBill < 68-0 := by linarith
  unfold Reset.limit at k
  have gap := (min_lt_iff.mp k).resolve_left (lt_irrefl _)
  dsimp only
  rw [total,Reset.limit,min_eq_right gap.le,sub_zero,Caps.power]
  have e := Reset.weight_pos false
  field_simp
  ring

theorem zero_only {m d : ℝ} (hm : allowed m) (hd : 0 ≤ d) :
    let cost := Reset.limit false 0 bestBill / 2
    (∃ E t, 0 < E ∧ Reset.fixed false 0 cost cost E ∧ works m d E t) ↔ d = 0 := by
  have h := Caps.optimized.1
  have p : 0 ≤ Reset.limit false 0 bestBill / 2 := by linarith [h.1]
  have z : 0 < bestBill :=
    div_pos (by linarith [currency.2.2.1]) (sq_pos_of_pos (sub_pos.mpr (spans.1.trans spans.2)))
  have e := spent_all
  dsimp only at e ⊢
  rw [funded_iff hm hd p p (by linarith [h.2]) (by rw [e];exact z),e,no_slack]
  exact ⟨fun q => le_antisymm q hd,fun q => q.le⟩

end Tolerance
