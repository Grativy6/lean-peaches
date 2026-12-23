import DuoTrace

noncomputable section
namespace Stripes.Duo
open Deep Run

variable {t j : ℕ}

def oddAt (t j : ℕ) := path (128*j+59) t
def evenAt (t j : ℕ) := path (128*j+78) t

def oddLabel (j : ℕ) : Verdict :=
  if j=0 ∨ j=7 ∨ j=8 ∨ j=15 then .divided else .lost

def evenLabel (j : ℕ) : Verdict :=
  if j=0 ∨ j=4 ∨ j=11 ∨ j=15 then .pending else .lost

theorem label_table : ∀ i : Fin 16,
    let x := 128*i.val+59
    let y := 128*i.val+78
    readTrail (routes x) (endCost x) 2=oddLabel i.val ∧
    readTrail (routes y) (endCost y) 2=evenLabel i.val := by decide +kernel

theorem two_steps (j : ℕ) :
    oddAt 2 j=oddLabel (j%16) ∧ evenAt 2 j=evenLabel (j%16) := by
  let i : Fin 16 := ⟨j%16,by omega⟩
  have note := all_paths i
  have table := label_table i
  dsimp only [i] at note table
  constructor
  · have same := period (k:=128*(j%16)+59) (l:=128*j+59) (Or.inl (by omega))
      (by decide : 2 ≤ 38) (by omega)
    exact same.trans ((play (by omega : (128*(j%16)+59)%8192=128*(j%16)+59)
      (by decide : addr 10 7 1 < 2^(7+1)) note.1 2).trans table.1)
  have same := period (k:=128*(j%16)+78) (l:=128*j+78) (Or.inr (by omega))
    (by decide : 2 ≤ 38) (by omega)
  exact same.trans ((play (by omega : (128*(j%16)+78)%8192=128*(j%16)+78)
    (by decide : addr 10 7 1 < 2^(7+1)) note.2 2).trans table.2)

theorem odd_fixed (old : 2 ≤ t) (j : ℕ) : oddAt t j=oddLabel (j%16) :=
  stays_done (two_steps j).1 (by unfold oddLabel;split <;> decide) old

theorem pair_two (j : ℕ) :
    (oddAt 2 j ≠ .lost ∧ evenAt 2 j ≠ .lost) ↔ j%16=0 ∨ j%16=15 := by
  rw [(two_steps j).1,(two_steps j).2]
  unfold oddLabel evenLabel
  split_ifs <;> simp_all
  omega

/-- Only two of the four still moving even words need their third
    split here. The other two already have a divided odd partner. -/
def shortRoute (high divided : Bool) : List (Note × Note) :=
  let tail : Note × Note :=
    if divided then (⟨21,33,1⟩,⟨21,33,1⟩) else (⟨20,32,0⟩,⟨20,32,0⟩)
  if high then [(⟨14,23,0⟩,⟨16,26,2⟩),(⟨19,31,2⟩,⟨17,26,0⟩),tail]
  else [(⟨16,26,2⟩,⟨14,23,0⟩),(⟨17,26,0⟩,⟨19,31,2⟩),tail]

def cross (j : ℕ) : Bool := decide (j%32=4 ∨ j%32=27)
def thirdNotes (j : ℕ) := shortRoute (j%16==11) (cross j)
def price (j : ℕ) := if cross j then 0 else 2

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem third_table : ∀ i : Fin 64, i.val%16=4 ∨ i.val%16=11 →
    track (128*i.val+78) 138 8 (price i.val) (thirdNotes i.val) := by decide +kernel

theorem third_stop (old : 3 ≤ t) (side : j%16=4 ∨ j%16=11) :
    evenAt t j=if cross j then .divided else .lost := by
  have recd := third_table ⟨j%64,by omega⟩ (by dsimp;omega)
  have step := play (by omega : (128*j+78)%8192=128*(j%64)+78)
    (by decide : addr 10 7 1 < 2^(7+1)) recd t
  have len : (thirdNotes (j%64)).length=3 := by
    unfold thirdNotes shortRoute;dsimp only;split <;> rfl
  have mod : cross (j%64)=cross j := by unfold cross;rw [Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 64)]
  rw [readTrail,len,ite_eq_right (by omega),price,mod] at step
  unfold evenAt path
  rw [step]
  cases cross j <;> decide

theorem crossing (old : 3 ≤ t) (j : ℕ) :
    (evenAt t j≠.lost ∧ oddAt t j=.lost) ↔ cross j=true := by
  by_cases side : j%16=4 ∨ j%16=11
  · rw [third_stop old side,odd_fixed (by omega)]
    have eq : oddLabel (j%16)=.lost := by unfold oddLabel;rw [ite_eq_right (by omega)]
    rw [eq]
    cases cross j <;> decide
  have no : cross j=false := by simp [cross];omega
  rw [no,odd_fixed (by omega)]
  by_cases h : j%16=0 ∨ j%16=15
  · rw [oddLabel,ite_eq_left (by omega)];simp
  have first : evenAt 2 j=.lost := by
    rw [(two_steps j).2,evenLabel,ite_eq_right (by omega)]
  have rest : evenAt t j=.lost := stays_done first (by decide) (by omega)
  simp [rest]

theorem cross_divided (old : 3 ≤ t) (yes : cross j=true) : evenAt t j=.divided := by
  have side : j%16=4 ∨ j%16=11 := by simp [cross] at yes;omega
  rw [third_stop old side,ite_eq_left yes]

end Stripes.Duo
