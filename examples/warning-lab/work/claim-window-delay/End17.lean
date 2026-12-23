import Layers17

namespace Window.Delay
open Window.Warning

theorem flattened (k L : ℕ) :
    plan k L = (List.range L).flatMap (band k) := by
  induction L with
  | zero => rfl
  | succ d ih => rw [advance,ih,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem to_twenty_one :
    (plan 17 33).length=474 ∧ shortlist 17=sampleRows := by
  rw [shortlist,show span 17=33 by decide,flattened,
    show List.range 33=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32] by decide +kernel]
  simp only [List.flatMap_cons,List.flatMap_nil,band,layer0,layer1,layer2,layer3,layer4,layer5,layer6,layer7,layer8,layer9,layer10,layer11,layer12,layer13,layer14,layer15,layer16,layer17,layer18,layer19,layer20,layer21,layer22,layer23,layer24,layer25,layer26,layer27,layer28,layer29,layer30,layer31,layer32]
  decide +kernel

theorem none_needed : ask 17 three=[] := by
  rw [ask,to_twenty_one.2]
  decide +kernel

theorem no_read (f : ℕ → Bool) : readFlags 17 three f=[35] := by
  rw [readFlags,none_needed]
  rfl

theorem via_tree (n : ℕ) : Extra n 17 ↔ n=35 := by
  rw [←exact_flags (by decide : 3≤17) (by decide) three_work.1,winners,no_read,List.mem_singleton]

theorem optimal_for_plan (m : ℕ) :
    (∃ cs, Checked 17 cs ∧ ask 17 cs=[] ∧ cs.length≤m) ↔ 3≤m := by
  have eq (cs : List Clock) : ask 17 cs=[] ↔ Handles cs := by
    simp [ask,to_twenty_one.2,List.eq_nil_iff_forall_not_mem,Handles]
  simpa only [eq] using exact_minimum m

end Window.Delay
