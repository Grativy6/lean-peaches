import Read55
import TotalFirst
open RunNames LineItems
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def timeBy : View :=
fun _ => three

def suffix : View :=
TotalFirst.Least six counts0 timeBy

def pre : View :=
TotalFirst.Place five suffix

def oldCode : Prop :=
TotalFirst.Code five six counts0 timeBy suffix pre

def sameBook : Prop :=
allN (fun i => allN (fun x => implies (ltN i five) (implies (ltN x (counts0 i))
  (eqN (words0 i x) (TotalFirst.Word suffix pre i x)))))

def paused : Prop :=
allN (fun i => allN (fun x => allN (fun y =>
  implies (ltN i five) (implies (ltN x (counts0 i)) (implies (ltN y (counts0 i))
  (eqN (TotalFirst.Head suffix i (words0 i x)) (TotalFirst.Head suffix i (words0 i y))))))))

def pastStop : Prop :=
both (eqN (OnePast.Seen five counts0 (Early 8 words0)) 48)
  (both (eqN (OnePast.Differences (counts0 two) (Early 8 words0 two)) 16)
    (both (eqN (OnePast.Differences (counts0 three) (Early 8 words0 three)) 32)
      (OnePast.allMatrix (fun u => OnePast.allMatrix (fun v =>
        implies (OnePast.Letters five 8 8 counts0 u v)
          (leN 48 (OnePast.Seen five counts0 u)))))))

def extraBit : Prop :=
both (deny (OnePast.Quiet five six three counts0))
  (OnePast.Quiet five 7 three counts0)

theorem old_code : oldCode := by
  exact (TotalFirst.construction_law five six counts0 timeBy).mpr
    ⟨positive_0,show 56≤64 by decide⟩

theorem same_book : sameBook := by
  have check : allTests 5 (fun i => allTests (counts0 i) (fun x =>
      sameN (words0 i x) (TotalFirst.Word suffix pre i x)))=true := by decide +kernel
  intro i x hi hx
  unfold eqN
  exact of_decide_eq_true ((allTests_iff _ _).mp ((allTests_iff _ _).mp check i hi) x hx)

theorem pause_check : paused := by
  intro i x y hi hx hy
  have a : words0 i x=TotalFirst.Word suffix pre i x := same_book i x hi hx
  have b : words0 i y=TotalFirst.Word suffix pre i y := same_book i y hi hy
  rw [a,b]
  exact TotalFirst.same_law _ _ _ _ _ _ i x y old_code hi hx hy

theorem fixed_check : pastStop := by
  refine ⟨obs_0.2.2.1,obs_0.2.2.2 2 (by decide),obs_0.2.2.2 3 (by decide),?_⟩
  exact limits_0.2.2.2.2.2.2

theorem extra_check : extraBit := by
  constructor
  · intro h
    have bad : 10≤8 := ((OnePast.quiet_law _ _ _ _).mp h).2.2.2 two (show 2<5 by decide)
    omega
  · apply (OnePast.quiet_law _ _ _ _).mpr
    refine ⟨show 3≤7 by decide,positive_0,show 5≤8 by decide,?_⟩
    intro i l
    change i<5 at l
    have r : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    change counts0 i≤16
    rcases r with rfl|rfl|rfl|rfl|rfl <;> decide
