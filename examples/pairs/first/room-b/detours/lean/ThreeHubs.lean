import Routes
open Peaches.Routes Peaches.Routes.Who Peaches.Routes.Supply

namespace ThreeHubs

def eqB (a b : Bool) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def yesB := true
def noB := false
def allWho (f : Who → Prop) := ∀ w, f w
def allSupply (f : Supply → Prop) := ∀ s, f s
def sameSource (s t : Supply) := s=t
def sameHub (x y : Who) := x=y

def ConstantLaw : Prop :=
allWho (fun early => allWho (fun gone => eqB (via early early gone) yesB))

def IsolatedLaw : Prop :=
both (eqB (via ben alice cara) noB)
  (both (eqB (via alice ben cara) noB) (eqB (via alice cara ben) noB))

def SameReplies : Supply → Supply → Prop :=
fun s t => allWho (fun out => eqB (live s out) (live t out))

def RecoverLaw : Prop :=
allSupply (fun s => allSupply (fun t => iffP (SameReplies s t) (sameSource s t)))

def NeedsThirdLaw : Prop :=
allWho (fun w =>
  both (negP (eqB (live (sole w) w) (live shared w)))
    (allWho (fun u => implies (negP (sameHub w u))
      (eqB (live (sole w) u) (live shared u)))))

def MissLaw : Prop :=
both (eqB (live (sole cara) alice) (live shared alice))
  (both (eqB (live (sole cara) ben) (live shared ben))
        (negP (sameSource (sole cara) shared)))

theorem constant_law : ConstantLaw := by
  exact Peaches.Routes.constant

theorem isolated_law : IsolatedLaw := by
  exact Peaches.Routes.isolated

theorem recover_law : RecoverLaw := by
  intro s t
  constructor
  · intro all
    exact Peaches.Routes.recover s t (Prod.ext (all alice) (Prod.ext (all ben) (all cara)))
  rintro rfl _
  rfl

theorem needs_third_law : NeedsThirdLaw := by
  intro w
  constructor
  · unfold negP eqB
    cases w <;> decide
  intro u
  unfold negP implies sameHub eqB
  cases w <;> cases u <;> decide

theorem miss_law : MissLaw := by
  unfold MissLaw both eqB negP sameSource
  decide

end ThreeHubs
