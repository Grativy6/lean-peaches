import Listener
namespace Trust
open Warning Clock

def seen (n : Nat) : Machine where
  start := bits n (fun _ => false)
  next := fun q x => bits n (fun i => decide (i=x) || digit q i)
  charge := fun q i => !(digit q i)

theorem remember (n : Nat) (h : List Nat) (i : Nat) (hi : i<n) :
    digit (after (seen n) h) i=true ↔ i∈h := by
  induction h with
  | nil => simp [after,seen,bit_eq n _ _ hi]
  | cons x h ih =>
    rw [after]
    change digit (bits n (fun j => decide (j=x) || digit (after (seen n) h) j)) i=true ↔ _
    rw [bit_eq n _ _ hi]
    simp [ih]

theorem unrestricted (n m : Nat) (r : Bool) (room : 2^n≤m) : serves n m r := by
  refine ⟨seen n,⟨Nat.lt_of_lt_of_le (size_bits n _) room,?_⟩,?_⟩
  · intro q i _ _
    exact Nat.lt_of_lt_of_le (size_bits n _) room
  · intro h _ _ i hi _
    change (!digit (after (seen n) h) i)=true ↔ _
    rw [← remember n h i hi]
    cases digit (after (seen n) h) i <;> decide

theorem exactPrice (n m : Nat) (r : Bool) : serves n m r ↔ Trust.price n ≤ m := by
  constructor
  · rintro ⟨L,fit,ok⟩
    exact lower ok fit
  · unfold Trust.price
    intro room
    split at room
    · exact unrestricted n m r room
    · exact ⟨listener n keepAll,fitMachine _ room,correctListener (fun _ _ _ _ _ _ => rfl)⟩

variable {n x y : Nat} {r : Bool} {keep : Policy}

theorem reachedPair (hx : x<n) (_hy : y<n) (ne : x≠y) :
    starts (listener n keep) x y=slot n x y := by
  change (listener n keep).next (slot n x x) y=_
  rw [turn hx hx]
  simp [Ne.symm ne]

theorem again (_hx : x<n) (_hy : y<n) (ne : x≠y) :
    live true [y,y,x] x := by
  simp [live,Clock.run,Clock.step,ne,Ne.symm ne,init,fade]

theorem allowedChoices (n : Nat) (r : Bool) (keep : Policy) :
    correct n r (listener n keep) ↔ permits n r keep := by
  refine ⟨?_,correctListener⟩
  intro ok active x y hx hy ne
  subst r
  have v := valid_cons hy (valid_cons hy (head_valid hx))
  have g : lawful true 2 [y,y,x] := ⟨pair_safe _ _ _,newest _ _ _⟩
  have answer := ok _ v g _ hx (again hx hy ne)
  cases h : keep x y
  · have step : after (listener n keep) [y,y,x]=slot n y y := by
      change (listener n keep).next (starts (listener n keep) x y) y=_
      rw [reachedPair hx hy ne,turn hx hy];simp [h]
    rw [step,table hy hy] at answer
    simp [ne] at answer
  · rfl
end Trust
