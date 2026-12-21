import Pascal

/- The multiplicity attached to each point of the triangle.
   Count words ending in a fixed symbol, with exactly n earlier symbols. -/
namespace Weights
open Arrival Events Pascal
variable {k n r f : Nat}

def atPoint (a : Fin k) (n r f : Nat) :=
  tally n fun w => if since a w=r ∧ changes a w=f then 1 else 0

theorem quiet (a : Fin k) (n : Nat) : atPoint a n 0 0 = 1 := by
  apply Eq.trans _ (fixed a n)
  apply Pascal.ext
  intro w _
  have p := (ClockPair.bounds a w).2.2
  by_cases h : changes a w=0
  · simp [h,p h]
  simp [h]

theorem impossible (a : Fin k) (h : ¬ClockPair.legal n r f) : atPoint a n r f = 0 := by
  have e : atPoint a n r f = tally (k:=k) n (fun _ => 0) := by
    apply Pascal.ext
    intro w l
    have q := ClockPair.bounds a w
    have ne : ¬ (since a w=r ∧ changes a w=f) := by
      rintro ⟨x,y⟩
      exact h (by rwa [l,x,y] at q)
    exact ite_eq_right ne
  rw [e,Pascal.all,Nat.mul_zero]

theorem wait (a : Fin k) (h : r≤n) (f : Nat) :
    atPoint a (n+1) r f = atPoint a n r f := by
  rw [atPoint,tally]
  refine (split_at a _ (x:=atPoint a n r f) (y:=0) ?_ ?_).trans (by simp)
  · simp [since,changes,atPoint]
  · intro b ne
    apply Eq.trans _ (show tally (k:=k) n (fun _ => 0) = 0 by simp [Pascal.all])
    apply Pascal.ext
    intro w e
    simp [since,ne,e,show ¬n+1=r by omega]

theorem last (a : Fin k) (r f : Nat) :
    atPoint a (r+1) (r+1) (f+1) = choose r f * (k-1)^(f+1) := by
  rw [atPoint,tally]
  refine (split_at a _ (x:=0) (y:=choose r f*(k-1)^f) ?_ ?_).trans ?_
  · apply Eq.trans _ (show tally (k:=k) r (fun _ => 0)=0 by simp [Pascal.all])
    apply Pascal.ext
    intro w e
    have l := index a w
    simp [since,show ¬since a w=r+1 by omega]
  · intro b ne
    apply Eq.trans _ (Pascal.next b r f)
    apply Pascal.ext
    intro w e
    simp [since,changes,ne,Ne.symm ne,e]
  rw [Nat.zero_add,Nat.pow_succ,Nat.mul_comm (k-1),Nat.mul_assoc]

theorem formula (a : Fin k) {r n} (l : r+1≤n) (f : Nat) :
    atPoint a n (r+1) (f+1) = choose r f * (k-1)^(f+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases q : r=n
    · subst r
      exact last a n f
    rw [wait a (by omega),ih (by omega)]

theorem binary (a : Fin 2) {r n} (l : r+1≤n) (f : Nat) :
    atPoint a n (r+1) (f+1) = choose r f := by
  rw [formula a l]
  simp

theorem two_peaks (a : Fin 2) :
    atPoint a 16 16 8=6435 ∧ atPoint a 16 16 9=6435 := by
  rw [binary a (r:=15) (n:=16) (by decide) 7,binary a (r:=15) (n:=16) (by decide) 8]
  decide

end Weights
