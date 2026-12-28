import Cuts10
namespace Window.Digit
open Finset Seven BinarySlices.Ticket

variable {m B : ℕ}

theorem phase_two (lo : 2≤m) (p : m%10=2) (l : 4≤B) : collisionAt m B := by
  have e : cut m 1 [2*m-1,2*m,2*m+1,2*m+2] := by
      refine ⟨by simp;omega,2*m-1,2*m+2,?_⟩
      intro x
      norm_num [present,Seven.present,right,left]
      omega
  have f : cut m 2 [2*m-2,2*m-1,2*m+2,2*m+3] := by
      refine ⟨by simp;omega,2*m-2,2*m+3,?_⟩
      intro x
      norm_num [present,Seven.present,right,left]
      omega
  refine ⟨1,2,_,_,by decide,e,f,l,l,(same_iff lo e f).mpr ?_⟩
  intro y
  rw [p]
  norm_num [lost,amount,show (2*m-2)%10=2 by omega,show (2*m-1)%10=3 by omega,
      show (2*m)%10=4 by omega,show (2*m+1)%10=5 by omega,show (2*m+2)%10=6 by omega,
      show (2*m+3)%10=7 by omega]
  omega

theorem other4 (lo : 2≤m) (p : m%10=4) (l : 2≤B) : collisionAt m B := by
  have e : cut m 1 [8,9] := by
    refine ⟨by simp,8,9,?_⟩
    intro x
    norm_num [present,Seven.present,right,left]
    omega
  have f : cut m 2 [3,4] := by
    refine ⟨by simp,3,4,?_⟩
    intro x
    norm_num [present,Seven.present,right,left]
    omega
  refine ⟨1,2,_,_,by decide,e,f,l,l,(same_iff lo e f).mpr ?_⟩
  intro y
  rw [p]
  norm_num [lost,amount]
  omega

theorem other8 (lo : 2≤m) (p : m%10=8) (l : 2≤B) : collisionAt m B := by
  have e : cut m 0 [6,7] := by
    refine ⟨by simp,6,7,?_⟩
    intro x
    norm_num [present,Seven.present,right,left]
    omega
  have f : cut m 2 [1,2] := by
    refine ⟨by simp,1,2,?_⟩
    intro x
    norm_num [present,Seven.present,right,left]
    omega
  refine ⟨0,2,_,_,by decide,e,f,l,l,(same_iff lo e f).mpr ?_⟩
  intro y
  rw [p]
  norm_num [lost,amount]
  omega

theorem other6 (lo : 2≤m) (p : m%10=6) (l : 2≤B) : collisionAt m B := by
  have e : cut m 0 [2,3] := by
    refine ⟨by simp,2,3,?_⟩
    intro x
    norm_num [present,Seven.present,right,left]
    omega
  have f : cut m 2 [2*m-1,2*m+2] := by
    refine ⟨by simp;omega,2*m-1,2*m+2,?_⟩
    intro x
    norm_num [present,Seven.present,right,left]
    omega
  refine ⟨0,2,_,_,by decide,e,f,l,l,(same_iff lo e f).mpr ?_⟩
  intro y
  rw [p]
  norm_num [lost,amount,show (2*m-1)%10=1 by omega,show (2*m+2)%10=4 by omega]
  omega

def limit (m : ℕ) := if m%10=2 then 4 else 2

theorem cuts (lo : 2≤m) (p : phase (m%10)) (B : ℕ) :
    collisionAt m B ↔ limit m≤B := by
  refine ⟨lower_bound lo p,?_⟩
  intro h
  unfold limit at h
  rcases p with p|p|p|p
  · exact phase_two lo p (by simpa [p] using h)
  · exact other4 lo p (by simpa [p] using h)
  · exact other8 lo p (by simpa [p] using h)
  · exact other6 lo p (by simpa [p] using h)

end Window.Digit
