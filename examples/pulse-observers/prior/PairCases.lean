import PairLimits

noncomputable section
namespace PairCases
open Ten Support Personal Gentle PairLimits Drain ExamplePrice

set_option maxHeartbeats 1500000

theorem swap :
    possible (pair 0.4 0.6) 1296.24 ∧ ¬ possible (pair 0.6 0.4) 1296.24 := by
  constructor
  · apply enough (x:=0.317204)
    all_goals norm_num [trial,bigger,charge,high,part,A,early,cost,speed,Tubes.rate,
      Tubes.S,Cross.splitRate,unitPrice,mc2,Rhythm.lo]
  · apply short (x:=0.317211)
    all_goals norm_num [trial,PairLimits.smaller,charge,low,high,part,A,early,cost,speed,
      Tubes.rate,Tubes.S,Cross.splitRate,unitPrice,mc2,Rhythm.lo]

/-- The same two numbers are inadequate when the pairing is lost. -/
theorem no_anonymous_reader :
    ¬ ∃ read : ℝ → ℝ → Prop, (∀ a b, read a b ↔ read b a) ∧
      ∀ a b, read a b ↔ possible (pair a b) 1296.24 := by
  rintro ⟨read,sym,ok⟩
  exact swap.2 ((ok _ _).mp ((sym _ _).mp ((ok _ _).mpr swap.1)))

theorem separately :
    possible (pair 0.25 1) 1500 ∧ possible (pair 1 0.25) 1500 := by
  constructor <;> apply enough (x:=0.365)
  all_goals norm_num [trial,bigger,charge,high,part,A,early,cost,speed,Tubes.rate,
    Tubes.S,Cross.splitRate,unitPrice,mc2,Rhythm.lo]

theorem estimate :
    1730 ≤ W (pair 0.25 0.25) 0.43 ∧ W (pair 0.25 0.25) 0.43 ≤ 1740 ∧
    0.632 < T (pair 0.25 0.25) 0.43 := by
  have k : trial 0.25 0.25 0.43 := by norm_num [trial]
  obtain ⟨⟨l,u⟩,s,_⟩ := box k
  refine ⟨le_trans ?_ l,u.trans ?_,lt_of_lt_of_le ?_ s⟩
  all_goals norm_num [PairLimits.smaller,charge,low,high,part,A,early,cost,speed,Tubes.rate,
    Tubes.S,Cross.splitRate,unitPrice,mc2,Rhythm.lo]

theorem change_bounds :
    -0.0000002 < change (pair 0.25 0.25) 0.43 ∧ change (pair 0.25 0.25) 0.43 < 0 := by
  let w := W (pair 0.25 0.25) 0.43
  have r : 0.00000651 < Support.rate 0.43 ∧ Support.rate 0.43 < 0.00000653 := by
    norm_num [Support.rate,Support.slope,unitPrice,mc2,Rhythm.lo]
  have l : 189000 ≤ halfGap-w := by
    unfold w; linarith [heat_bounds.1,estimate.2.1]
  have u : halfGap-w ≤ 190000 := by
    unfold w;linarith [heat_bounds.2.1,estimate.1]
  have p : 0 < halfGap-w := by linarith
  have s := pow_le_pow_left₀ (by norm_num) l 3
  have t := pow_le_pow_left₀ p.le u 3
  have m : 0.00000653 < meterRate w ∧ meterRate w < 0.0000067 := by
    unfold meterRate Support.slope
    constructor <;> field_simp <;> linarith [heat_bounds.2.2.1,heat_bounds.2.2.2]
  change -0.0000002 < Support.rate 0.43 - meterRate w ∧ Support.rate 0.43 - meterRate w < 0
  constructor <;> linarith [m.1,m.2,r.1,r.2]

theorem together (Y : ℝ) : ¬ possible (pair 0.25 0.25) Y := by
  rintro ⟨v,r,h,_⟩
  have z : zone 0.43 := ⟨by linarith [tail_bounds.2],by norm_num⟩
  have bound := Compare.support r h z
  have pos : 0 ≤ spread (cap v) := by
    have l := speed_pos
    have j := cap_pos r.1
    have u := j 1
    have p := j 3
    have a := j 5
    have b := j 7
    have d := j 9
    have e := j 11
    have f := j 13
    have i := j 14
    have k := j 15
    have q := j 16
    unfold spread early late
    positivity
  have m := mul_le_mul_of_nonpos_left
    (show W (pair 0.25 0.25) 0.43 - spread (cap v) ≤ 1740 by
      linarith only [pos,estimate.2.1]) change_bounds.2.le
  linarith only [bound,m,estimate.2.2,change_bounds.1,base_bounds.2.1]

end PairCases
