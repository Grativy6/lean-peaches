import SevenAgain
open Window.Cover
noncomputable section

namespace SixEndings

def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
abbrev Menu := Finset Window.Cover.End
def everyMenu (f : Menu → Prop) := ∀ s, f s
def six : Menu := sevenList.toFinset
def lengthOf (s : Menu) := s.card
def covers (s : Menu) := Exact (Slice 7 9 0) s
def positions := (rows 7 9 0).card

def SixLaw : Prop :=
both (eqN (lengthOf six) 6) (covers six)

def LeastLaw : Prop :=
everyMenu (fun s => implies (covers s) (leN 6 (lengthOf s)))

def CountLaw : Prop :=
eqN positions 167

theorem six_law : SixLaw := by
  unfold SixLaw both eqN lengthOf covers six
  rw [← Window.Cover.seven_atlas]
  exact ⟨Window.Cover.six_endings.1,Window.Cover.atlas_exact 7 9 0 (by decide)⟩

theorem least_law : LeastLaw := by
  exact Window.Cover.six_endings.2

theorem count_law : CountLaw := by
  exact Window.Cover.seven_rows

end SixEndings
