import Mathlib.Tactic

/-! The one-width promise turns the pair into a robust positive test.
The integrated ratios and the pointwise free shape bounds are external. -/
noncomputable section
namespace RingLab.History
open Set

def accepts (early final : ℝ) : Prop := 0 < final ∧ final ≤ 15*early

structure Observed (a b g early final : ℝ) : Prop where
  gain : 0 < g
  paid : 0 < a
  earlyLo : 0.997*g*a ≤ early
  earlyHi : early ≤ 1.003*g*a
  finalLo : 0.997*g*(a+b) ≤ final
  finalHi : final ≤ 1.003*g*(a+b)

variable {a b g early final : ℝ}

theorem standard (h : Observed a b g early final) (hb : 0 ≤ b)
    (frac : 0.0728*b ≤ a) : accepts early final := by
  have ga := mul_pos h.gain h.paid
  have gb := mul_nonneg h.gain.le hb
  constructor
  · linarith only [ga,gb,h.finalLo]
  · linarith only [ga,gb,h.earlyLo,h.finalHi,mul_le_mul_of_nonneg_left frac h.gain.le]

theorem width {w : ℝ} (h : Observed a b g early final)
    (far : 9.5 ≤ w → a ≤ 0.070*b) (ok : accepts early final) : w < 9.5 := by
  by_contra! bad
  have f := mul_le_mul_of_nonneg_left (far bad) h.gain.le
  linarith only [mul_pos h.gain h.paid,f,h.finalLo,h.earlyHi,ok.2]

/-- Completing the square for an intermediate heat step gives variance
(3-t)(w+2t)/(w+6) per coordinate. Bound it uniformly on the loaded interval. -/
theorem variance {t w : ℝ} (ht : t ∈ Icc (0:ℝ) 2) (hw : 2 ≤ w) :
    0.75 ≤ (3-t)*(w+2*t)/(w+6) := by
  rw [le_div_iff₀ (by linarith : 0 < w+6)]
  have c := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr ht.2)
  have q := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  linarith only [c,q,hw]

theorem bridge {s : ℝ} (hs : 0.75 ≤ s) :
    0.9946 < 1 - 0.02*(0.4/(2*s)) := by
  rw [← mul_div_assoc,lt_sub_comm,div_lt_iff₀ (by linarith : 0 < 2*s)]
  linarith

/-- M is the free peak. V is the loaded speed at that radius and U is
the loaded speed at an arbitrary exterior radius. -/
theorem edge {M V U w : ℝ} (m : 0 < M) (bound : w < 9.5)
    (thin : w ≤ 2 → U ≤ 0.81*M ∧ 0.98*M ≤ V)
    (wide : 2 ≤ w → w ≤ 9.5 → U ≤ 0.9942*M ∧ 0.9946*M ≤ V) : U < V := by
  rcases le_total w 2 with h|h
  · linarith [(thin h).1,(thin h).2]
  · linarith [(wide h bound.le).1,(wide h bound.le).2]

#print axioms standard
#print axioms width
#print axioms variance
#print axioms bridge
#print axioms edge
end RingLab.History
