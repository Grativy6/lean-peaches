import Margin

/-! The CHARTER example from 3 to 7 separates a change of coordinates
on a record from a new measurement at the same absolute accuracy.
The unit GPPR coding is measured in the source axes of this example. -/
noncomputable section
namespace PrimeRibbon.Instrument
open CleanPeaches.CorpusReceipt PrimeRibbon.Margin Real

def original (t : ℝ) (p : ℕ) := if p=2 then axis t else axis (2*t)
def recut (t : ℝ) (p : ℕ) := transport F3 F7 (original t p)

theorem chord (t : ℝ) :
    Margin.sq (original t 2) (original t 3)=2-2*cos t := by
  have a : cos (2*t)*cos t + sin (2*t)*sin t=cos t := by
    rw [←cos_sub,show 2*t-t=t by ring]
  simp only [original,if_true,show (3:ℕ)≠2 by decide,if_false,Margin.sq,axis]
  nlinarith [sin_sq_add_cos_sq t,sin_sq_add_cos_sq (2*t)]

theorem span {t : ℝ} (ok : Window t) :
    3 < Margin.sq (original t 2) (original t 3) ∧ Margin.sq (original t 2) (original t 3)<4 := by
  have hp := Real.pi_pos
  obtain ⟨lo,hi⟩ := ok
  have a := cos_lt_cos_of_nonneg_of_le_pi (by linarith) hi.le lo
  rw [cos_pi_sub,cos_pi_div_four] at a
  have b := cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl hi
  rw [cos_pi] at b
  have rt : 1 < √2 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
  rw [chord]
  constructor <;> linarith

theorem expand (p q : Pt) :
    16*Margin.sq p q ≤ 9*Margin.sq (transport F3 F7 p) (transport F3 F7 q) := by
  simp only [Margin.sq,transport,F3,F7]
  nlinarith [sq_nonneg (p.2-q.2)]

/-- Retaining any function of the old sample pairs alongside all
total signed areas does not guarantee the history at unit error. -/
theorem reprint {t : ℝ} (ok : Window t) {k : ℕ} (nonempty : 0<k)
    {A : Type*} (post : (Fin k → Pt × Pt) → A) :
    ¬Decodes floorView path (post ∘ @Report.pair (original t) 1 k) := by
  intro yes
  have bad := (can_read (original t) 1 k).mp ((decodes_iff ..).mpr
    (fun x y ef ep => (decodes_iff ..).mp yes x y ef (congrArg post ep)))
  have := (span ok).2
  rcases bad with h|h
  · omega
  linarith

/-- Reacquire the two positions using the new steps with the
same unit error bound on the new plane. -/
theorem measure {t : ℝ} (ok : Window t) (k : ℕ) :
    Decodes floorView path (@Report.pair (recut t) 1 k) := by
  apply (can_read ..).mpr
  right
  unfold recut
  linarith [(span ok).1,expand (original t 2) (original t 3)]

theorem golden_test {k : ℕ} (pos : 0<k) :
    ¬Decodes floorView path (@Report.pair (original golden) 1 k) ∧
    Decodes floorView path (@Report.pair (recut golden) 1 k) :=
  ⟨reprint PrimeRibbon.inside pos id,measure PrimeRibbon.inside k⟩

#print axioms PrimeRibbon.Instrument.reprint
#print axioms PrimeRibbon.Instrument.measure
#print axioms PrimeRibbon.Instrument.golden_test
end PrimeRibbon.Instrument
