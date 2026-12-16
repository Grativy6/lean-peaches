import AfterPrime

/-! Nine and sixty-five are different starting views. The original
sender has an intact list for subsequent questions in both exercises. -/
namespace MissingReply
open BinarySlices CleanPeaches.CorpusReceipt

def kept : List ℕ := [0,2,3,6,7,9]

def agrees9 (i : Model) := ∀ x ∈ kept, reply 1 x i = true

theorem two_at_nine (i : Model) : agrees9 i ↔ i = 0 ∨ i = 2 := by
  simp only [agrees9,reads]
  revert i
  decide +kernel

theorem lost_two (i : Model) (agree : agrees9 i) :
    (∀ x, reply 1 x i = true ↔ x ∈ kept ∨
      (i = 0 ∧ x ∈ ([4,5] : List ℕ)) ∨ (i = 2 ∧ x ∈ ([1,8] : List ℕ))) := by
  intro x
  rw [reads]
  rcases (two_at_nine i).mp agree with rfl|rfl <;>
    norm_num [key,mate,ceiling,kept] <;> omega

def nine (f : ℕ) : Stock := fun i => if i = 1 then 0 else f+1

theorem follow_nine (r h e f : ℕ) :
    plan (reply 1) (r+1) h (nine f) e ↔ gap e f ≤ h := by
  rw [remaining _ (low_targets (by decide : 1 ≤ 1))]
  simp [nine,total,resolved_iff,live,gap]
  omega

theorem six_questions : menu 4 = [1,16,32,64,49,33] := by decide

/-- The six-slice prime report permits all three. Keep the record
and ask for design identity on actual reachable replies. -/
theorem receipt (k e f : ℕ) (xs : List ℕ) :
    let ask := reply (6*k+4)
    Decodes (fun w : Story ask xs (start f) e => (Ticket.view (6*k+4) w.val.2,w.val.1))
      (fun w => w.val.2) (fun _ => ()) ↔
    fits ask xs (start f) e := by
  dsimp only
  rw [←fixed_iff,←on_reachable,decodes_iff,decodes_iff]
  constructor
  · intro yes a b eq r
    exact yes a b (Prod.ext ((every_six_tie k _).trans (every_six_tie k _).symm) eq) r
  intro yes a b eq r
  exact yes a b (congrArg Prod.snd eq) r

theorem last_unit :
    allViews 4 0 9 5 0 ∧ ¬allViews 4 0 8 5 0 ∧
    allViews 4 1 8 5 0 ∧ ¬allViews 4 1 7 5 0 ∧
    allViews 4 2 7 5 0 ∧ ¬allViews 4 2 6 5 0 := by
  have h : Ticket.closed 4 := by unfold Ticket.closed; decide +kernel
  simp only [after_prime (n:=4) (by decide),ite_eq_left h]
  decide +kernel

#print axioms follow_nine
#print axioms receipt
#print axioms last_unit
end MissingReply
