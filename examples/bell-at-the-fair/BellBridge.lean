import PieFair
import Triangle
import Bell

/-! Two actual connections to the Christmas handoffs. -/

namespace BellBridge

def one (a b : Bool) := a.toNat + b.toNat = 1

theorem flip_rule : Triangle.Rule one true := by
  intro a b
  unfold Triangle.iffP one Triangle.eqD
  cases a <;> cases b <;> decide

/-- The three-stall board is the all-flip obstruction in Three Reviewers. -/
theorem triangle :
    Triangle.Local Bool one one one ∧ ¬ Triangle.Fits Bool one one one := by
  apply (Triangle.obstruction_law one one one).mpr
  exact ⟨true,true,true,flip_rule,flip_rule,flip_rule,rfl⟩

theorem no_original {n : Nat} (odd : n % 2 = 1) (x : PieFair.Row) :
    ¬ PieFair.Fits n (fun _ => 1) x := by
  intro hx
  have h : ∀ i, PieFair.walk (fun _ => 1) (x 0) i =
      if i % 2 = 0 then x 0 else 1 - x 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [PieFair.walk, ih]
      split <;> split <;> omega
  have e := PieFair.forced hx n (Nat.le_refl _)
  rw [hx.2.2, h] at e
  split at e <;> omega

def painted (u : Bell.Card) : PieFair.Row :=
  fun i => if i+1 = u.k then (Bell.repair u : Int) else 1

theorem fits_painted {n : Nat} (odd : n % 2 = 1) {u : Bell.Card}
    (hu : Bell.Legal n u) : PieFair.Fits n (painted u) (fun i => Bell.qty u i) := by
  refine ⟨fun _ _ => by simp, ?_, ?_⟩
  · intro i _
    have e := Bell.edge u i
    dsimp only [painted]
    split at e <;> rename_i t
    · rw [ite_eq_left t]; omega
    · rw [ite_eq_right t]; omega
  · exact congrArg Int.ofNat (Bell.encoded odd hu).2.2.1

/-- Even an observer who permits ANY nonnegative integer sales can reconstruct
every stall once the correct amount appears at the correct place. -/
theorem after_repaint {n : Nat} (odd : n % 2 = 1) {u : Bell.Card}
    (hu : Bell.Legal n u) (x : PieFair.Row) (hx : PieFair.Fits n (painted u) x) :
    ∀ i < n, x i = (Bell.qty u i : Int) := by
  have hy := fits_painted odd hu
  have same : ∀ y : PieFair.Row, PieFair.Fits n (painted u) y →
      y 0 = PieFair.walk (painted u) 0 n - y 0 := by
    intro y h
    have e := PieFair.forced h n (Nat.le_refl _)
    rw [h.2.2, PieFair.alternate, ite_eq_right (show n % 2 ≠ 0 by omega)] at e
    exact e
  intro i hi
  apply (PieFair.stall_iff hx hy i hi).mpr
  have a := same x hx
  have b := same _ hy
  omega

end BellBridge
