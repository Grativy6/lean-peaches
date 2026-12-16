import Slip

/-! A handoff after asking 1,16,32 and receiving one no, two blanks.
The note depends only on the position of that no. Both the decider
and the reader know which questions a note selects. -/
namespace Mailing
open CleanPeaches.CorpusReceipt

def fitsNote (i : Name) (w : World) := yes w (i,false) = false
def separates (S : Pool) (qs : List Slot) :=
  ∀ u v, S u → S v → qs.map (yes u) = qs.map (yes v) → u.1 = v.1

def trials (i j : Name) : Pool := fun w => fitsNote i w ∨ fitsNote j w
def onePlan (i : Name) : List Slot := [(i,true),(next i,false)]
def smallNote (i : Name) := decide (i=2)
def bitPlan (b : Bool) : List Slot :=
  if b then [(2,true),(0,false)] else [(0,false),(0,true),(1,true)]

def carries {A : Type} (note : Name → A) (ask : A → List Slot) :=
  ∀ i j, note i = note j → ∀ u v, fitsNote i u → fitsNote j v →
    (ask (note i)).map (yes u) = (ask (note j)).map (yes v) → u.1 = v.1

abbrev Handoff := {h : Name × World // fitsNote h.1 h.2}
def transcript {A : Type} (note : Name → A) (ask : A → List Slot) (h : Handoff) :=
  (note h.val.1, (ask (note h.val.1)).map (yes h.val.2))

theorem recorded {A : Type} (note : Name → A) (ask : A → List Slot) :
    Decodes (transcript note ask) (fun h => h.val.2.1) (fun _ => ()) ↔ carries note ask := by
  rw [decodes_iff]
  constructor
  · intro ok i j eq u v a b same
    exact ok ⟨(i,u),a⟩ ⟨(j,v),b⟩ (Prod.ext eq same) rfl
  rintro ok ⟨⟨i,u⟩,a⟩ ⟨⟨j,v⟩,b⟩ same _
  exact ok i j (Prod.mk.inj same).1 u v a b (Prod.mk.inj same).2

theorem all_possible (i j : Name) : ∃ w, fitsNote i w ∧ w.1 = j :=
  ⟨(j,some (i,false)),by simp [fitsNote,yes]⟩

theorem exact_position : carries id onePlan := by
  unfold carries fitsNote
  decide +kernel

theorem bit_enough : carries smallNote bitPlan := by
  unfold carries fitsNote
  decide +kernel

theorem no_note_four : carries (fun _ => ()) (fun _ =>
    [(0,false),(0,true),(1,false),(1,true)]) := by
  unfold carries fitsNote
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem need_two : ∀ i : Name, ∀ x : Slot, ¬separates (fitsNote i) [x] := by
  unfold separates fitsNote
  decide +kernel

set_option maxHeartbeats 18000000 in
theorem need_three : ∀ i j : Name, i ≠ j → ∀ x y : Slot, ¬separates (trials i j) [x,y] := by
  unfold separates trials fitsNote
  decide +kernel

set_option maxHeartbeats 18000000 in
theorem need_four : ∀ x y z : Slot, ¬separates full [x,y,z] := by
  unfold separates full
  decide +kernel

theorem cannot_merge {A : Type} {note : Name → A} {ask : A → List Slot}
    (two : ∀ a, ∃ x y, ask a = [x,y]) (ok : carries note ask) : Function.Injective note := by
  intro i j same
  by_contra ne
  obtain ⟨x,y,list⟩ := two (note i)
  have alt : ask (note j) = [x,y] := by rw [←same,list]
  apply need_three i j ne x y
  intro u v a b eq
  rcases a with a|a <;> rcases b with b|b
  · exact ok i i rfl u v a b (by rwa [list])
  · exact ok i j same u v a b (by rwa [list,alt])
  · exact ok j i same.symm u v a b (by rwa [list,alt])
  exact ok j j rfl u v a b (by rwa [alt])

theorem no_note (x y z : Slot) :
    ¬carries (fun _ => ()) (fun _ => [x,y,z]) := by
  intro ok
  apply need_four x y z
  intro u v _ _ eq
  exact ok u.1 v.1 rfl u v (by simp [fitsNote,yes]) (by simp [fitsNote,yes]) eq

#print axioms cannot_merge
#print axioms no_note
end Mailing
