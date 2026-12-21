import Preview

/- Six lines of a diagram suffice to break every causal writer.
   The diagram scales to every unsafe length and stride.
   Only three different labels are needed. -/
namespace Fork
open Stride

abbrev Mark := Fin 3

def label (o J i : Nat) : Mark :=
  if i = o+J+1 then 2 else if i < o ∨ i = o+1 then 1 else 0

def track (o J n : Nat) := List.ofFn fun i : Fin n => label o J i.val

theorem at_slot {o J n i : Nat} (h : i<n) :
    (track o J n)[i]? = some (label o J i) := by
  simp [track,h]

theorem decode {o J n i : Nat} {a : Mark} (hit : (track o J n)[i]? = some a) :
    label o J i = a := by
  obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp hit
  simpa [track] using e

theorem locked {s J n d} (h : 1 + offset s < J) (size : J+1+offset s < n)
    (del : s=true ∨ d=0) : ¬ Preview.knows (track (offset s) J n) s J d := by
  let o := offset s
  change 1 + o < J at h
  change J+1+o < n at size
  have small : o ≤ 1 := by cases s <;> simp [o,offset]
  let L := track o J n
  have left : L[o]? = some 0 := by
    rw [at_slot (n:=n) (i:=o) (by omega)]
    simp [label,show o ≠ o+J+1 by omega]
  have right : L[o+2]? = some 0 := by
    rw [at_slot (n:=n) (i:=o+2) (by omega)]
    simp [label,show o+2 ≠ o+J+1 by omega]
  have start : s = true → L[0]? = some 0 → False := by
    intro hs hit
    have e : o=1 := by simp [o,offset,hs]
    have l := decode hit
    simp [e,label] at l
  have one : L[o+1]? = some 1 := by
    rw [at_slot (n:=n) (i:=o+1) (by omega)]
    simp [label,show J ≠ 0 by omega]
  have two : L[o+J+1]? = some 2 := by
    rw [at_slot (n:=n) (i:=o+J+1) (by omega)]
    simp [label]
  have lo : reachable L s J 0 [0,1] := by
    exact ⟨o,⟨by omega,by omega,left,fun p q => (start p q).elim⟩,
      o+1,⟨by omega,by omega,one,by simp [left]⟩,True.intro⟩
  have hi : reachable L s J 0 [0,2] := by
    exact ⟨o+2,⟨by omega,by omega,right,fun p q => (start p q).elim⟩,
      o+J+1,⟨by omega,by omega,two,by simp [right]⟩,True.intro⟩
  have pad : ∀ t : Mark, reachable L s J 0 [0,t] →
      reachable L s J 0 (0::(List.replicate d 0 ++ [t])) := by
    rintro t ⟨j,m,p⟩
    exact ⟨j,m,Preview.wait_here d m.2.2.1 p⟩
  have strip : ∀ (t : Mark) j, Preview.start L s J 0 (List.replicate d 0 ++ [t]) j →
      Preview.start L s J 0 [t] j := by
    rintro t j ⟨m,p⟩
    refine ⟨m,?_⟩
    rcases del with hs|hd
    · have cut : ∀ k, reachable L s J j (List.replicate k 0 ++ [t]) → reachable L s J j [t] := by
        intro k
        induction k with
        | zero => exact fun q => q
        | succ k ih =>
          rw [List.replicate_succ,List.cons_append]
          rintro ⟨i,u,q⟩
          have eq := u.2.2.2 hs m.2.2.1
          subst i
          exact ih q
      exact cut d p
    · subst d
      exact p
  refine Preview.obstruction (pad 1 lo) (pad 2 hi)
    (Preview.same_view (Nat.le_refl _) _ _) (by simp) ?_
  intro j one' two'
  obtain ⟨m,k,a,_⟩ := strip 1 j one'
  obtain ⟨_,w,b,_⟩ := strip 2 j two'
  have e := decode m.2.2.1
  have f := decode a.2.2.1
  have g := decode b.2.2.1
  have l := a.1
  have u := b.2.1
  simp only [label] at e f g
  have x : w = o+J+1 := by
    split at g
    · assumption
    · split at g <;> contradiction
  have y : k ≤ o+1 := by
    split at f
    · contradiction
    · split at f
      · omega
      · contradiction
  split at e
  · contradiction
  · split at e
    · contradiction
    · omega

theorem lock {s J n} (h : 1 + offset s < J) (size : J+1+offset s < n) :
    ¬ causal (track (offset s) J n) s J :=
  fun p => locked h size (Or.inr rfl) (Preview.causal_preview p 0)

/-- Every track of this length over three symbols admits a causal
    writer exactly in the following two regions. The positive
    directions in Stride hold for every alphabet. -/
theorem boundary (s : Bool) (J n : Nat) :
    (∀ L : List Mark, L.length = n → causal L s J) ↔
      J ≤ 1+offset s ∨ n ≤ J+1+offset s := by
  constructor
  · intro h
    by_cases hs : J ≤ 1+offset s
    · exact Or.inl hs
    right
    apply Nat.le_of_not_gt
    intro size
    exact lock (Nat.lt_of_not_ge hs) size (h _ (by simp [track]))
  · rintro (h|h) L e
    · exact causal_of (small L h)
    · exact causal_of (short L (by omega))

theorem four : ¬ causal ([0,1,0,2] : List Mark) false 2 := by
  exact lock (n:=4) (s:=false) (J:=2) (by decide) (by decide)

theorem six : ¬ causal ([1,0,1,0,0,2] : List Mark) true 3 := by
  exact lock (n:=6) (s:=true) (J:=3) (by decide) (by decide)

end Fork
