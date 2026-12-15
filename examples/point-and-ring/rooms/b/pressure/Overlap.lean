import TurnGraph
import OffClock

/-! Two angles cover [1,3] but the turn on their overlap is missing.
The two candidates are actual signed plane mixtures. -/
noncomputable section
namespace RingLab.Gauge
open Real Finset RingLab.Mixture CleanPeaches.Layer

def amps : Fin 3 → ℝ := ![-45/49,175/49,-108/49]
def widths : Fin 3 → ℝ := ![1,2,4]

theorem live (i : Fin 3) : 0 < widths i := by fin_cases i <;> norm_num [widths]

def other : World := ⟨g amps widths (1/2),Fin 3,inferInstance,amps,widths,live,rfl⟩

theorem original_readout :
    reading 1 original = 1/256 ∧ two original = (3/56,3/80) ∧
    record (3/2) (5/2) original = 1/35 := by
  constructor
  · rw [(standard (by norm_num : (0:ℝ)≤1)).1]; norm_num [widthAt]
  unfold two record original classic turn
  rw [one_turn (by norm_num) (by norm_num) (by norm_num),
    one_turn (by norm_num) (by norm_num) (by norm_num),
    one_turn (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem other_turn {u v : ℝ} (hu : 0≤u) (hv : 0≤v) : record u v other =
    ∑ i, amps i * (v-u)/((widths i + 2*u)*(widths i+2*v)) := by
  change turn (g amps widths (1/2)) u v = _
  unfold turn g
  rw [intervalIntegral.integral_finsetSum (s:=univ) (fun i _ => rate (live i) hu hv (amps i))]
  exact sum_congr rfl fun i _ => one_turn (live i) hu hv _

set_option maxHeartbeats 900000 in
theorem other_readout :
    reading 1 other = 1/256 ∧ two other = (3/56,3/80) ∧
    record (3/2) (5/2) other = 79/2744 := by
  constructor
  · change well (g amps widths (1/2)) 1 = _
    rw [well,(pairings amps widths amps widths (by norm_num) live live).2]
    norm_num [Fin.sum_univ_succ,widths,amps,width]
  unfold two
  rw [other_turn (by norm_num) (by norm_num),
    other_turn (by norm_num) (by norm_num),
    other_turn (by norm_num) (by norm_num)]
  norm_num [Fin.sum_univ_succ,widths,amps]

theorem shifted : ¬peak other := by
  intro yes
  have d := radial_first amps widths (1/2) 3 4
  have h := Axis.stationary d yes
  norm_num [g,g₁,amps,widths,width,Fin.sum_univ_succ,ω] at h
  have a : exp (-(4/7)) < exp (-(2/5)) := exp_lt_exp.mpr (by norm_num)
  linarith [exp_pos (-(2/5))]

theorem overlap_missing :
    OpenAt two (reading 1) peak original ∧
    ¬ CleanPeaches.CorpusReceipt.Decodes two peak (reading 1) := by
  have one : peak original := sound extra_edge
  exact that_does_not_follow (x:=original) (y:=other)
    (original_readout.2.1.trans other_readout.2.1.symm)
    (original_readout.1.trans other_readout.1.symm) one shifted

theorem overlap_matters :
    OpenAt two (reading 1) peak original ∧ Permits three (reading 1) peak original :=
  ⟨overlap_missing.1, extra_edge⟩

#print axioms original_readout
#print axioms other_readout
#print axioms shifted
#print axioms overlap_matters
end RingLab.Gauge
