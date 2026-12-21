import CompareTail

/- Deliberately fitted controls. The cells were chosen AFTER looking
   at the band. These are demonstrations of selection, not predictions. -/
namespace Selection
open Weights Readings CompareTail

def sumCells : List Point → Nat
  | [] => 0
  | (r,f)::xs =>
    (if r=0 then 1 else Pascal.choose (r-1) (f-1)) + sumCells xs

def valid (x : Point) : Bool :=
  decide (x.1≤16 ∧ x.2≤x.1 ∧ (x.2=0 → x.1=0))

theorem verified (a : Fin 2) {xs : List Point}
    (ok : xs.all valid=true) (nd : xs.Nodup) :
    mass a 16 xs=sumCells xs := by
  induction xs with
  | nil => exact Readings.none a 16
  | cons x xs ih =>
    obtain ⟨r,f⟩ := x
    obtain ⟨fresh,p⟩ := List.nodup_cons.mp nd
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have h := of_decide_eq_true ok.1
    change r≤16 ∧ f≤r ∧ (f=0 → r=0) at h
    rw [include_one a 16 _ fresh,ih ok.2 p,sumCells]
    change atPoint a 16 r f + _ = _
    cases r with
    | zero =>
      have v : f=0 := by omega
      rw [v,quiet]
      rfl
    | succ r =>
      cases f with
      | zero => omega
      | succ f =>
        rw [binary a h.1]
        simp

def yes : List Point := [(12,2),(12,4)]
def pool : List Point := yes ++ [(7,3),(12,5),(16,5),(15,7)]
def otherYes : List Point := [(14,2),(12,5)]
def otherPool : List Point := otherYes ++ [(7,4),(16,5),(16,12),(16,8)]

theorem controlled (a : Fin 2) :
    mass a 16 yes=176 ∧ mass a 16 pool=4889 ∧
    mass a 16 otherYes=343 ∧ mass a 16 otherPool=9528 := by
  rw [verified a (xs:=yes) (by decide) (by decide),
      verified a (xs:=pool) (by decide) (by decide),
      verified a (xs:=otherYes) (by decide) (by decide),
      verified a (xs:=otherPool) (by decide) (by decide)]
  decide

theorem opposite (a : Fin 2) :
    hit (mass a 16 yes) (mass a 16 pool) ∧
    hit (mass a 16 otherYes) (mass a 16 otherPool) ∧
    1000000000 * mass a 16 yes > 35999177 * mass a 16 pool ∧
    1000000000 * mass a 16 otherYes < 35999177 * mass a 16 otherPool := by
  obtain ⟨x,y,u,v⟩ := controlled a
  rw [x,y,u,v]
  unfold hit
  decide

theorem numerator_subset : yes ⊆ pool ∧ otherYes ⊆ otherPool := by
  exact ⟨List.subset_append_left _ _,List.subset_append_left _ _⟩

end Selection
