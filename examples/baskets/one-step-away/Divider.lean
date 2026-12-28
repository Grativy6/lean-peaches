import Courier
namespace OneStep
open RunNames Retired CompleteTable Keep Roof QuietLine

def joinRows (r t : Frame) := r ++ t
def sameRows (r t : Frame) := r = t
def someDecider (f : (Frame → Prop) → Prop) := ∃ a, f a
def threeOn := bits7 true true true false false false false
def left16 := tray ++ [threeOn]
def right14 := tray.tail

def BothSafe : Frame → Frame → Prop :=
fun r t => both (Works seven r zero zero one) (Works seven t zero zero one)

def EqualHalves : Frame → Frame → Prop :=
fun r t => both (eqN (size r) fifteen) (eqN (size t) fifteen)

def Thirty : Frame → Frame → Prop :=
fun r t => eqN (size (joinRows r t)) (times two fifteen)

def DividerLaw : Prop :=
allFrame (fun r => allFrame (fun t => implies (Thirty r t)
  (iffP (BothSafe r t)
    (both (EqualHalves r t)
      (allSeen (fun s => both (eqN (load seven r one s) one)
                               (eqN (load seven t one s) one)))))))

def CutLaw : Prop :=
allFrame (fun r => allFrame (fun t =>
 implies (sameRows (joinRows r t) (joinRows tray tray))
    (iffP (BothSafe r t) (eqN (size r) fifteen))))

def ShiftLaw : Prop :=
both (sameRows (joinRows tray tray) (joinRows left16 right14))
  (both (BothSafe tray tray)
    (both (deny (BothSafe left16 right14))
      (eqN (Width seven (writeRows right14 (HalfRule seven)) threeOn) three)))

def AnswerLaw : Prop :=
deny (someDecider (fun answer => allFrame (fun r => allFrame (fun t =>
  implies (Thirty r t) (iffP (answer (joinRows r t)) (BothSafe r t))))))

theorem divider_law : DividerLaw := by
  intro r t h
  change (r ++ t).length = 30 at h
  rw [List.length_append] at h
  constructor
  · rintro ⟨u,v⟩
    have low (z : Frame) (ok : Works 7 z 0 0 1) : 15 ≤ z.length :=
      (seven_law z.length).mp ⟨z,Nat.le_refl _,ok⟩
    have a := low r u
    have b := low t v
    have x : r.length = 15 := by omega
    have y : t.length = 15 := by omega
    exact ⟨⟨x,y⟩,fun s => ⟨(partition_law r x).mp u s,(partition_law t y).mp v s⟩⟩
  · rintro ⟨⟨x,y⟩,all⟩
    exact ⟨(partition_law r x).mpr (fun s => (all s).1),
           (partition_law t y).mpr (fun s => (all s).2)⟩

theorem two_safe : BothSafe tray tray := by
  have a := (partition_law tray inventory_law.1).mpr inventory_law.2
  exact ⟨a,a⟩

theorem cut_law : CutLaw := by
  intro r t h
  change r ++ t = tray ++ tray at h
  constructor
  · intro ok
    have total : Thirty r t := by
      change (r ++ t).length = 30
      rw [h]; rfl
    exact ((divider_law _ _ total).mp ok).1.1
  · intro sizeR
    have len : r.length = tray.length := sizeR
    have eq := List.append_inj h len
    rw [eq.1,eq.2]
    exact two_safe

theorem shift_law : ShiftLaw := by
  have same : sameRows (joinRows tray tray) (joinRows left16 right14) := by
    unfold joinRows sameRows left16
    rw [List.append_assoc]
    rfl
  refine ⟨same,two_safe,?_,?_⟩
  · intro h
    have x : 16 = 15 := ((cut_law left16 right14 (Eq.symm same)).mp h)
    contradiction
  · let width := Width 7 (writeRows right14 (HalfRule 7)) threeOn
    have upper : width ≤ 3 := fromCenter (ceiling_law 7).1 threeOn (r:=right14)
      (x:=empty) List.mem_cons_self
    have miss : load 7 right14 2 threeOn = 0 := by decide +kernel
    change width = 3
    by_cases e : width ≤ 2
    · have hit := (near_iff 7 2 right14 threeOn).mp ((balanced_law 7 _ _ _).mpr e)
      omega
    · omega

theorem answer_law : AnswerLaw := by
  rintro ⟨answer,ok⟩
  have good := (ok tray tray rfl).mpr two_safe
  have eq : joinRows tray tray = joinRows left16 right14 := shift_law.1
  rw [eq] at good
  exact shift_law.2.2.1 ((ok left16 right14 (by unfold Thirty; rw [← eq]; rfl)).mp good)

end OneStep
