import Shapes
import Client

/-! Translation to the actual subset-sum membership question.
The original prime report was made before this local loss. -/
namespace Mailing
open MissingReply BinarySlices.Ticket

abbrev number := OneLoss.position

theorem inject {n : ℕ} (pos : 1 ≤ n) : Function.Injective (number n) :=
  OneLoss.distinct pos

theorem honest {n : ℕ} (pos : 1 ≤ n) (x : Slot) (i : Name) :
    reply n (number n x) i = decide (i ≠ x.1) := by
  unfold number OneLoss.position
  split
  · simp only [high_targets pos x.1 i,ne_comm (a:=x.1)]
  simp only [low_targets pos x.1 i,ne_comm (a:=x.1)]

noncomputable def stored (n : ℕ) (i : Name) (loss : Option ℕ) (a : ℕ) :=
  OneLoss.stored (reply n) a i loss

theorem actual {n : ℕ} (pos : 1 ≤ n) (w : World) (x : Slot) :
    stored n w.1 (w.2.map (number n)) (number n x) = yes w x := by
  rw [stored,OneLoss.stored,honest pos]
  rcases w with ⟨i,_|y⟩
  · simp [yes]
  simp [yes,(inject pos).eq_iff]
  exact Bool.and_comm ..

/-- All possible real losses have representatives on the six slots.
An unqueried loss has the same effect here as no loss. -/
theorem all_losses {n : ℕ} (pos : 1 ≤ n) (i : Name) (a : Option ℕ) :
    ∃ w : World, w.1 = i ∧ ∀ x, stored n i a (number n x) = yes w x := by
  by_cases seen : ∃ y, a = some (number n y)
  · obtain ⟨y,rfl⟩ := seen
    exact ⟨(i,some y),rfl,actual pos (i,some y)⟩
  refine ⟨(i,none),rfl,fun x => ?_⟩
  have ne : a ≠ some (number n x) := fun eq => seen ⟨x,eq⟩
  simp [stored,OneLoss.stored,honest pos,ne,yes]

/-- On the restricted hard family every other numerical lookup
is constant. Additional questions elsewhere cannot lower the bound. -/
theorem away (n a : ℕ) (outside : ∀ x, number n x ≠ a) (w : World) :
    stored n w.1 (w.2.map (number n)) a = decide (a ≤ BinarySlices.ceiling n) := by
  have left : a ≠ key n w.1 := Ne.symm (outside (w.1,false))
  have right : a ≠ mate n w.1 := Ne.symm (outside (w.1,true))
  have ne : w.2.map (number n) ≠ some a := by
    cases w.2 with
    | none => simp
    | some x => simpa using outside x
  apply Bool.eq_iff_iff.mpr
  simp [stored,OneLoss.stored,ne,reads,left,right]

theorem six_order : [number 4 (0,false),number 4 (0,true),number 4 (1,false),
    number 4 (1,true),number 4 (2,false),number 4 (2,true)] = [1,64,16,49,32,33] := by
  decide +kernel

theorem same_view (k : ℕ) (u v : World) :
    view (6*k+4) u.1 = view (6*k+4) v.1 :=
  (every_six_tie k u.1).trans (every_six_tie k v.1).symm

end Mailing
