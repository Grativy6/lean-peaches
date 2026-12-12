module

public import CleanPeaches.Translation.Permits
public import CleanPeaches.Translation.RowOnNine
import Mathlib.Tactic.FinCases

/-! The same reading can settle one question and leave another open. -/

@[expose] public section

namespace CleanPeaches.Layer

open CorpusReceipt

namespace Nine

open RowOnNine

def tag (_ : Fin 3) : Unit := ()
abbrev first (i : Fin 3) := 3 ∣ (state i).1
abbrev second (i : Fin 3) := 3 ∣ (state i).2
def extra (i : Fin 3) := decide (3 ∣ (state i).1)

theorem two_questions (i : Fin 3) :
    Permits readRow tag second i ∧ OpenAt readRow tag first i := by
  have all (j : Fin 3) : second j := by fin_cases j <;> decide +kernel
  have yes : first 0 := by decide +kernel
  have no : ¬first 1 := by decide +kernel
  exact ⟨fun j _ _ => all j,
    fun h => no (h 1 (by rw [read_nine,read_nine]) rfl),
    fun h => h 0 (by rw [read_nine,read_nine]) rfl yes⟩

theorem gap : ¬Decodes readRow first tag :=
  (that_does_not_follow (f:=readRow) (r:=tag) (P:=first) (x:=0) (y:=1)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)).2

theorem repaired : Decodes readRow first extra := by
  apply (decodes_iff ..).mpr
  intro i j _ e
  unfold extra at e
  apply propext
  exact ⟨fun h => of_decide_eq_true (e.symm.trans (decide_eq_true h)),
    fun h => of_decide_eq_true (e.trans (decide_eq_true h))⟩

end Nine

/-- Even when the validity verdict is sound, a separate grant can
vary. These are declared abstract cases, no cryptography is modeled. -/
theorem signature_is_not_a_grant :
    OpenAt (fun x : Bool × Bool => x.1) (fun _ => ()) (fun x => x.2=true) (true,true) :=
  (that_does_not_follow (f:=fun x : Bool × Bool => x.1) (r:=fun _ => ())
    (P:=fun x => x.2=true) (x:=(true,true)) (y:=(true,false)) rfl rfl rfl (by decide)).1

end CleanPeaches.Layer
