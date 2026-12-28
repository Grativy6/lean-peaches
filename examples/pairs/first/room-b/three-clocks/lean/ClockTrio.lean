import Identification
open Window.Delay

namespace ClockTrio

def eqN (a b : Nat) := a = b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
abbrev Clocks := List Clock
def allClocks (p : Clocks → Prop) := ∀ cs, p cs
def checked := Checked 17
def size (cs : Clocks) := cs.length
def failed (cs : Clocks) (n : Nat) := reject 17 n cs = true
def rightThree (cs : Clocks) := cs.Perm three
def triple := three
def omit38 : Clocks := [⟨19,18⟩,⟨41,20⟩,⟨67,66⟩]
def omit47 : Clocks := [⟨19,18⟩,⟨29,28⟩,⟨67,66⟩]
def omit142 : Clocks := [⟨19,18⟩,⟨37,36⟩,⟨23,11⟩]

def AllThree : Clocks → Prop :=
fun cs => both (failed cs 38) (both (failed cs 47) (failed cs 142))

def ForcedLaw : Prop :=
allClocks (fun cs => implies (eqN (size cs) 3) (implies (checked cs)
 (implies (AllThree cs) (rightThree cs))))

def WorksLaw : Prop :=
both (checked triple) (AllThree triple)

def MissingLaw : Prop :=
both (both (checked omit38) (both (negP (failed omit38 38)) (both (failed omit38 47) (failed omit38 142))))
 (both (both (checked omit47) (both (failed omit47 38) (both (negP (failed omit47 47)) (failed omit47 142))))
       (both (checked omit142) (both (failed omit142 38) (both (failed omit142 47) (negP (failed omit142 142))))))

theorem forced_law : ForcedLaw := by
  intro cs len valid yes
  exact Window.Delay.forced len valid yes

theorem works_law : WorksLaw := by
  refine ⟨Window.Delay.three_work.1,?_⟩
  unfold AllThree both failed triple
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem missing_law : MissingLaw := by
  unfold MissingLaw both checked omit38 omit47 omit142 negP failed
  decide +kernel

end ClockTrio
