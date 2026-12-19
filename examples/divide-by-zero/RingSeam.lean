import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic.Linarith

/- A heading is an actual point on the unit circle. A bit that
   travels with the unoriented line must distinguish opposite headings. -/
noncomputable section
namespace RingSeam
open Filter Topology

def separates (b : Circle → Bool) : Prop := ∀ z, b (-z) ≠ b z

theorem no_discrete_label {D : Type} [TopologicalSpace D] [DiscreteTopology D]
    (b : Circle → D) (h : ∀ z, b (-z) ≠ b z) : ¬ Continuous b := by
  intro hc
  exact h 1 (hc.isConst_of_preconnectedSpace (-1) 1)

theorem no_continuous_bit (b : Circle → Bool) (h : separates b) : ¬ Continuous b :=
  no_discrete_label b h

theorem antipodal_continuity {b : Circle → Bool} (h : separates b) (z : Circle) :
    ContinuousAt b z ↔ ContinuousAt b (-z) := by
  have turn : ∀ w : Circle, ContinuousAt b w → ContinuousAt b (-w) := by
    intro w hw
    have hc : ContinuousAt (fun u : Circle => b (-u)) (-w) :=
      (show ContinuousAt b (- -w) from by simpa using hw).comp
        (continuous_neg.continuousAt (x := -w))
    have hn : Continuous Bool.not := continuous_of_discreteTopology
    apply (hn.continuousAt.comp hc).congr
    exact Eventually.of_forall (fun u => (Bool.not_eq).mpr (h u))
  exact ⟨turn z, fun g => by simpa using turn (-z) g⟩

theorem unavoidable {b : Circle → Bool} (h : separates b) :
    ∃ z, ¬ ContinuousAt b z ∧ ¬ ContinuousAt b (-z) := by
  have e : ¬ ∀ z, ContinuousAt b z := fun g => no_continuous_bit b h (continuous_iff_continuousAt.mpr g)
  obtain ⟨z,hz⟩ := not_forall.mp e
  exact ⟨z,hz,fun neg => hz ((antipodal_continuity h z).mpr neg)⟩

/-- Rotate the chosen heading p to the positive real axis. -/
def side (p z : Circle) : ℝ := ((z : ℂ) / (p : ℂ)).im

theorem side_continuous (p : Circle) : Continuous (side p) := by
  have c : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtypeVal
  exact Complex.continuous_im.comp (c.div_const (p:ℂ))

theorem side_neg (p z : Circle) : side p (-z) = -side p z := by
  simp [side, neg_div]

theorem on_diameter (p z : Circle) : side p z = 0 ↔ z = p ∨ z = -p := by
  constructor
  · intro hz
    have hu := (z / p).normSq_coe
    unfold side at hz
    rw [Complex.normSq_apply, Circle.coe_div, hz, zero_mul, add_zero] at hu
    have e : ((z:ℂ)/(p:ℂ)).re ^ 2 = (1:ℝ)^2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · left
      have hq : (z:ℂ)/(p:ℂ) = 1 := Complex.ext h hz
      exact Circle.coe_inj.mp ((div_eq_one_iff_eq p.coe_ne_zero).mp hq)
    · right
      have hq : (z:ℂ)/(p:ℂ) = -1 := by
        apply Complex.ext
        · simpa using h
        · simpa using hz
      apply Circle.coe_inj.mp
      simpa using (div_eq_iff p.coe_ne_zero).mp hq
  · rintro (rfl|rfl)
    · simp [side]
    · rw [side_neg]
      simp [side]

/-- Use the upper open half and include p. The other endpoint is excluded. -/
def flag (p z : Circle) : Bool := by
  classical
  exact decide (0 < side p z ∨ z = p)

theorem flag_true (p z : Circle) : flag p z = true ↔ 0 < side p z ∨ z = p := by
  simp [flag]

theorem positive (p : Circle) : flag p p = true := (flag_true p p).mpr (Or.inr rfl)

theorem negative (p : Circle) : flag p (-p) = false := by
  have h := (on_diameter p (-p)).mpr (Or.inr rfl)
  simp [flag,h,p.neg_ne_self]

theorem flag_correct (p : Circle) : separates (flag p) := by
  intro z
  rcases lt_trichotomy (side p z) 0 with h | h | h
  · have ne : z ≠ p := fun e => h.ne ((on_diameter p z).mpr (Or.inl e))
    have yes := (flag_true p (-z)).mpr (Or.inl (by rw [side_neg]; exact neg_pos.mpr h))
    rw [yes]
    exact Ne.symm (fun eq => ((flag_true p z).mp eq).elim (not_lt.mpr h.le) ne)
  · rcases (on_diameter p z).mp h with e|e
    · rw [e,negative,positive]; decide
    · rw [e,neg_neg,positive,negative]; decide
  · have ne : -z ≠ p := by
      intro e
      have ez : z = -p := by rw [← e,neg_neg]
      exact h.ne' ((on_diameter p z).mpr (Or.inr ez))
    rw [(flag_true p z).mpr (Or.inl h)]
    intro e
    exact ((flag_true p (-z)).mp e).elim (by rw [side_neg]; exact not_lt.mpr (neg_nonpos.mpr h.le)) ne

theorem regular_off {p z : Circle} (h : side p z ≠ 0) : ContinuousAt (flag p) z := by
  rcases lt_or_gt_of_ne h with hn|hp
  · apply (continuousAt_const (y:=false)).congr
    filter_upwards [(side_continuous p).continuousAt.eventually_lt continuousAt_const hn] with w hw
    have hw' : side p w < 0 := hw
    have he : w ≠ p := fun e => hw'.ne ((on_diameter p w).mpr (Or.inl e))
    simp [flag,he,not_lt.mpr hw'.le]
  · apply (continuousAt_const (y:=true)).congr
    filter_upwards [continuousAt_const.eventually_lt (side_continuous p).continuousAt hp] with w hw
    exact ((flag_true p w).mpr (.inl hw)).symm

/-- Every p works. There are exactly two bad headings, on one line. -/
theorem exactly_there (p z : Circle) :
    ¬ ContinuousAt (flag p) z ↔ z = p ∨ z = -p := by
  constructor
  · intro bad
    exact (on_diameter p z).mp (by_contra fun h => bad (regular_off h))
  · obtain ⟨w,bad,opp⟩ := unavoidable (flag_correct p)
    have on := (on_diameter p w).mp (by_contra fun h => bad (regular_off h))
    have atp : ¬ ContinuousAt (flag p) p := by
      rcases on with e|e
      · rwa [e] at bad
      · rwa [e,neg_neg] at opp
    rintro (rfl|rfl)
    · exact atp
    · exact fun hc => atp ((antipodal_continuity (flag_correct p) p).mpr hc)

end RingSeam
