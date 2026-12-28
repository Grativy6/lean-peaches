import Cases
import Bottleneck

namespace SixQuestions
open Overlap Printer RunNames ThirdChoice

def allList (p : List Nat → Prop) := ∀ xs, p xs
def size (xs : List Nat) := xs.length
def Room : Nat → Prop :=
fun budget => somePlan (fun t => someSheet (fun f => someSheet (fun g =>
  both (leN (depth t) budget) (both (Correct three t) (Guaranteed three t three f g)))))

def BottleneckLaw : Prop :=
allN (fun d => allPlan (fun t => allList (fun x =>
  implies (Domain x) (implies (Good t x) (implies (leN (depth t) (successor d))
    (leN (size x) (power d)))))))

def FiveLaw : Prop :=
deny (Room five)

def SixLaw : Prop :=
allN (fun budget => iffP (Room budget) (leN six budget))

theorem bottleneck_law : BottleneckLaw := fun d _ _ => capacity d

theorem five_law : FiveLaw := by
  rintro ⟨t,f,g,time,valid,room⟩
  obtain ⟨pattern,member,kept⟩ := generated room 9 (opening valid)
  have domain : Domain axis := ⟨by decide,fun _ m => m⟩
  exact impossible 2 domain (t:=t) (fun i _ j _ => valid _ _) kept time (covered _ member)

theorem six_law : SixLaw := by
  intro budget
  constructor
  · rintro ⟨t,f,g,time,valid,room⟩
    change 6 ≤ budget
    apply Decidable.byContradiction
    intro bad
    exact five_law ⟨t,f,g,Nat.le_trans time (show budget ≤ 5 by omega),valid,room⟩
  · intro enough
    exact ⟨ThirdChoice.Tree,leftSheet,rightSheet,enough,verdict_law,three_law⟩

end SixQuestions
