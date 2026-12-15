import PressureTurn
import OffClock

/-! For one interval beginning at the pressure time s, the turn must end
at 1+2s to settle this record. An arbitrary signed two-width change
suffices to defeat every other ending time. -/
noncomputable section
namespace RingLab.Gauge
open Real RingLab.Mixture CleanPeaches.Layer

def changeFlow (s b : ℝ) : Flow :=
  ((1+2*s)*(1+2*b)) • Axis.narrow + (-((2+2*s)*(2+2*b))) • classic

theorem change_ok (s b : ℝ) : Realized (changeFlow s b) :=
  plus (times _ Axis.realize_narrow) (times _ realized_classic)

variable {s b t : ℝ}

theorem change_read (hs : 0≤s) (ht : 0≤t) :
    turn (changeFlow s b) s t = 2*(t-s)*(b-t)/((1+2*t)*(2+2*t)) := by
  have a := times ((1+2*s)*(1+2*b)) Axis.realize_narrow
  rw [changeFlow, affine_turn a realized_classic hs ht]
  simp only [turn,Axis.narrow,classic, Pi.smul_apply,smul_eq_mul]
  rw [intervalIntegral.integral_const_mul,
      one_turn (by norm_num) hs ht,one_turn (by norm_num) hs ht]
  field_simp
  ring

theorem change_crest (hs : 0≤s) (hb : 0≤b) {z : ℝ} (hz : z ≠ 0) :
    ¬PeakAtFour ((classic + z • changeFlow s b) 3) := by
  let u := (1+2*s)*(1+2*b)
  let v := -((2+2*s)*(2+2*b))
  have h : Axis.narrow 3 = ω 1 7 := by unfold Axis.narrow;norm_num [width]
  have positive : 0 < u*ω 1 7 4 := by unfold u ω; positivity
  have d := (first 1 8 4).fun_add
    ((((first 1 7 4).const_mul u).fun_add ((first 1 8 4).const_mul v)).const_mul z)
  intro top
  simp only [Pi.add_apply,Pi.smul_apply,changeFlow,at_three,h] at top
  have stat := Axis.stationary d top
  exact (mul_ne_zero hz positive.ne') (by linarith)

theorem wrong_end (hs : 0≤s) (hb : 0≤b) (ne : b ≠ Axis.matchTime s) :
    OpenAt (record s b) (reading s) peak original ∧
    ¬ CleanPeaches.CorpusReceipt.Decodes (record s b) peak (reading s) := by
  let H := changeFlow s b
  have h : Realized H := change_ok s b
  have ht : 0≤Axis.matchTime s := by unfold Axis.matchTime;positivity
  have hit : innerP classic H s ≠ 0 := by
    rw [cross_turn hs h,show H=changeFlow s b from rfl,change_read hs ht]
    have ds : Axis.matchTime s - s ≠ 0 := by unfold Axis.matchTime;linarith
    have db := sub_ne_zero.mpr ne
    unfold widthAt
    exact div_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ds) db)
      (by positivity)) (by positivity)
  have energy : well H s ≠ 0 := by
    intro z
    let x := -(well classic s+1)/(2*innerP classic H s)
    have bound := well_nonneg (classic+x • H) s
    rw [quadratic hs realized_classic h,z] at bound
    have eq : x * (2*innerP classic H s) = -(well classic s+1) :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hit)
    linarith
  let z := -2*innerP classic H s / well H s
  have nz : z ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hit) energy
  let other : World := ⟨classic + z • H,plus realized_classic (times z h)⟩
  have data : record s b original = record s b other := by
    change turn classic s b = turn (classic + z • H) s b
    rw [affine_turn realized_classic h hs hb,show H=changeFlow s b from rfl,change_read hs hb]
    ring
  have matchP : reading s original = reading s other := by
    change well classic s = well (classic + z • H) s
    rw [quadratic hs realized_classic h]
    have eq : z * well H s = -2*innerP classic H s := div_mul_cancel₀ _ energy
    linear_combination -z * eq
  exact that_does_not_follow (x:=original) (y:=other) data matchP
    (sound (chord hs)) (change_crest hs hb nz)

theorem iff_end (hs : 0≤s) (hb : 0≤b) :
    Permits (record s b) (reading s) peak original ↔ b = 1+2*s := by
  constructor
  · exact fun ok => Classical.byContradiction fun h => (wrong_end hs hb h).1.1 ok
  rintro rfl F turns p
  apply chord hs F _ p
  exact congrArg cos turns

#print axioms change_read
#print axioms wrong_end
#print axioms iff_end
end RingLab.Gauge
