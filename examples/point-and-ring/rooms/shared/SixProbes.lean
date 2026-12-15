import ProbeBudget
import BudgetTest

/-! Feed the outward work allowance into Room A's exact probe price.
The angular slope bound at each time is specified relative to the reference
speed. Supply is a matched budget, not a measurement of the alternatives. -/
noncomputable section
namespace RingLab.ChargeClock
open Real Set

variable {a ν b t C h x J U : ℝ}

def level (C a ν b t : ℝ) := |v C (width a ν t) b 0|

theorem level_pos (hc : C ≠ 0) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (ht : 0≤t) :
    0 < level C a ν b t := by
  have hs := positive ha hv ht
  apply abs_pos.mpr
  unfold v ω
  exact mul_ne_zero hb.ne' (mul_ne_zero (div_ne_zero hc (by positivity)) (exp_pos _).ne')

theorem level_sq (C : ℝ) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (ht : 0≤t) :
    level C a ν b t ^ 2 = speedSq C (width a ν t) (b^2) := by
  rw [level, sq_abs, (twins C ha hv hb ht).2.2]

/-- Scale the error parameter in the equal-energy opposite-spin test by √54.
The result is precisely the budget threshold for the whole-circle question. -/
theorem price_ratio (hu : 0<U) (hh : 0<h) (hj : 0<J) :
    Probe.Funded U (4*U) h J ↔ ¬common U ((√54*h)/√J) := by
  rw [Probe.six hu hh, div_lt_iff₀ (by positivity), distinguish _ (by positivity) hj,
    mul_pow, sq_sqrt (by norm_num : (0:ℝ)≤54)]

/-- The unperturbed credit is supplied equally to all competing profiles. -/
def reliableAt (C a ν b h t : ℝ) :=
  let U := level C a ν b t
  Probe.Funded U (4*U) h (earned C a ν b t)

theorem payment (hc : C ≠ 0) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (hh : 0<h) (ht : 0≤t) :
    reliableAt C a ν b h t ↔
    54*h^2 < earned C a ν b t * speedSq C (width a ν t) (b^2) := by
  have p := level_pos hc ha hv hb ht
  unfold reliableAt
  dsimp only
  rw [Probe.six p hh,div_lt_iff₀ (by positivity),level_sq C ha hv hb ht]

/-- The same clock maximizes both margins. If any time pays for the
whole-circle guarantee, this one does, even allowing arbitrary probe counts. -/
theorem any_time_iff_best (hc : C ≠ 0) (ha : 0<a) (hv : 0<ν) (hb : 0<b)
    (hh : 0<h) (hx : x ∈ Ioo 0 (min 4 (z a b))) (he : slope (z a b) x = 0) :
    (∃ t ≥ 0, reliableAt C a ν b h t) ↔ reliableAt C a ν b h (clock a ν b x) := by
  obtain ⟨pos,better⟩ := best_time ha hv hb hc hx he
  constructor
  · rintro ⟨t,ht,ok⟩
    rcases eq_or_ne t (clock a ν b x) with rfl|ne
    · exact ok
    exact (payment hc ha hv hb hh pos.le).mpr
      (lt_trans ((payment hc ha hv hb hh ht).mp ok) (better t ht ne))
  exact fun ok => ⟨_,pos.le,ok⟩

theorem reference_payment (hc : C ≠ 0) (hh : 0<h) :
    ∃ T ∈ Ioo (632214/1000000:ℝ) (632215/1000000:ℝ),
    ((∃ t ≥ 0, reliableAt C 2 (1/2) 2 h t) ↔ reliableAt C 2 (1/2) 2 h T) := by
  obtain ⟨T,whereT,better⟩ := reference_best hc
  have pos : 0 ≤ T := le_trans (by norm_num) whereT.1.le
  have rule {r : ℝ} (hr : 0 ≤ r) := payment hc (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<2) hh hr
  refine ⟨T, whereT, ⟨?_,fun ok => ⟨T,pos,ok⟩⟩⟩
  rintro ⟨t,ht,ok⟩
  rcases eq_or_ne t T with rfl|ne
  · exact ok
  exact (rule pos).mpr (lt_trans ((rule ht).mp ok) (better t ht ne))

end RingLab.ChargeClock
