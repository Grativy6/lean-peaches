import Disclose
namespace Clerk
open Thumb Cause

def common (k : Nat) (z : Tags) (v : Board) :=
  ∃ u, Restores z v u ∧ votes true u + spent z ≤ k ∧ votes false u + spent z ≤ k
def sameWorld (k s m : Nat) (v : Board) :=
  ∃ z, allowed (blanks v) k s m z ∧ common k z v
def replies (v : Board) := votes true v + votes false v
def masks (z : Tags) := z.count covered

/-- Every number of covered yes replies is realizable on the actual masked seats. -/
theorem choose_yes {z : Tags} {v : Board} {q : Nat} (e : z.length=blanks v)
    (le : q ≤ masks z) : ∃ u, Restores z v u ∧ votes true u = votes true v + q := by
  unfold masks at le
  unfold blanks at e
  unfold votes
  induction v generalizing z q with
  | nil =>
    have eq : z=[] := by simpa using e
    subst z
    simp at le
    exact ⟨[],.nil,by simp [le]⟩
  | cons x v ih =>
    cases x with
    | some x =>
      obtain ⟨u,r,h⟩ := ih (by simpa using e : z.length=v.count none) le
      exact ⟨some x::u,.visible x r,by cases x <;> simp [h] <;> omega⟩
    | none =>
      cases z with
      | nil => simp at e
      | cons c z =>
        have align : z.length=v.count none := by simpa using e
        cases c with
        | refusal =>
          obtain ⟨u,r,h⟩ := ih align (by simpa using le : q ≤ z.count covered)
          exact ⟨none::u,.refused r,by simpa using h⟩
        | delay =>
          obtain ⟨u,r,h⟩ := ih align (by simpa using le : q ≤ z.count covered)
          exact ⟨none::u,.delayed r,by simpa using h⟩
        | covered =>
          cases q with
          | zero =>
            obtain ⟨u,r,h⟩ := ih align (Nat.zero_le _)
            exact ⟨some false::u,.hidden false r,by simpa using h⟩
          | succ q =>
            obtain ⟨u,r,h⟩ := ih align (by simpa using le : q ≤ z.count covered)
            exact ⟨some true::u,.hidden true r,by simp [h,Nat.add_assoc]⟩

theorem total {z : Tags} {v u : Board} (r : Restores z v u) :
    replies u = replies v + masks z := by
  have t := tally u
  have s := tally v
  have := cover_effect (recovers r).1 true
  unfold replies masks
  omega

theorem common_iff {k : Nat} {z : Tags} {v : Board} (e : z.length=blanks v) :
    common k z v ↔ truth k z v true ∧ truth k z v false ∧
      replies v + masks z + 2*spent z ≤ 2*k := by
  constructor
  · rintro ⟨u,r,p,q⟩
    have t := total r
    unfold replies at *
    exact ⟨⟨u,r,q⟩,⟨u,r,p⟩,by omega⟩
  · rintro ⟨yes,no,t⟩
    rw [truth_iff _ e] at yes no
    simp only [Bool.not_true,Bool.not_false] at yes no
    obtain ⟨u,r,h⟩ := choose_yes e
      (show votes false v + masks z + spent z - k ≤ masks z by omega)
    have d := total r
    unfold replies at *
    exact ⟨u,r,by omega,by omega⟩

theorem paid (k s m : Nat) (v : Board) :
    sameWorld k s m v ↔ Fits true k s m v ∧ Fits false k s m v ∧
      replies v + (blanks v-s) + low (blanks v) s m ≤ 2*k := by
  constructor
  · rintro ⟨z,p,h⟩
    obtain ⟨yes,no,t⟩ := (common_iff p.1).mp h
    refine ⟨(erase_causes ..).mp ⟨z,p,yes⟩,(erase_causes ..).mp ⟨z,p,no⟩,?_⟩
    have := (limits p).1
    have := amount z
    unfold masks at t
    unfold allowed at p
    omega
  · rintro ⟨y,n,t⟩
    rw [fits_iff] at y n
    have p := prepare (w:=blanks v) (k:=k) (s:=s) (m:=m) (Nat.le_refl _)
      (by unfold low high;omega)
    refine ⟨_,p.1,(common_iff p.1.1).mpr ?_⟩
    rw [truth_iff _ p.1.1,truth_iff _ p.1.1,p.2]
    have f : masks (prepared (blanks v) s m (low (blanks v) s m)) =
        blanks v-low (blanks v) s m-s := by simp [masks,prepared,List.count_replicate]
    rw [f]
    unfold low at *
    omega
end Clerk
