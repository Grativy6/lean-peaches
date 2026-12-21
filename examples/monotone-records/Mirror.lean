import Flip

/- Free repeats on a binary track. Two changes leading to a copy
   make the earlier copy sufficient on every short enough track. -/
namespace Mirror
open Stride

def covers (L : List Bool) (J i j : Nat) : Prop :=
  ∀ xs, reachable L false J j xs → reachable L false J i xs

theorem final {L : List Bool} {J i j : Nat} (e : L[i]? = L[j]?)
    (near : L.length ≤ j+1) : covers L J i j := by
  intro xs
  induction xs with
  | nil => exact fun _ => True.intro
  | cons b xs ih =>
    rintro ⟨k,r,h⟩
    have l := r.1
    have u := reachable_label r
    have eq : k=j := by omega
    subst k
    exact ⟨i,stay (e.trans r.2.2.1),ih h⟩

theorem last_two {L : List Bool} {J i j t : Nat} {a : Bool}
    (here : L[i]? = some a) (there : L[j]? = some a) (next : move L false J i (!a) t)
    (near : L.length ≤ j+2) :
    covers L J i j := by
  intro xs
  induction xs generalizing j with
  | nil => exact fun _ => True.intro
  | cons b xs ih =>
    rintro ⟨k,r,h⟩
    have l := r.1
    by_cases eq : b=a
    · subst b
      exact ⟨i,stay here,ih r.2.2.1 (by omega) h⟩
    have ne : k ≠ j := by
      intro e
      subst k
      exact eq (Option.some.inj (r.2.2.1.symm.trans there))
    rw [Bool.eq_not_of_ne eq] at r ⊢
    exact ⟨t,next,final (next.2.2.1.trans r.2.2.1.symm) (by omega) _ h⟩

/-- If b lies within two steps and a first flip u is already
    available before b, a second flip exists at or before b.
    Inspect the last level within one step, capped at b. -/
theorem relay {L : List Bool} {J t u b : Nat} {a : Bool}
    (m : move L false J t (!a) u) (le : u ≤ b) (hit : L[b]? = some a)
    (near : b ≤ t + 2*J) :
    ∃ v w, move L false J t (!a) v ∧ move L false J v a w ∧ w ≤ b := by
  let k := min (t+J) b
  have t0 := m.1
  have t1 := m.2.1
  have floor : u ≤ k := by unfold k;omega
  have ceiling : k ≤ b := Nat.min_le_right _ _
  have stop : k ≤ t+J := Nat.min_le_left _ _
  obtain ⟨bn,_⟩ := List.getElem?_eq_some_iff.mp hit
  have kn : k < L.length := by omega
  have e := List.getElem?_eq_getElem kn
  by_cases eq : L[k]=a
  · rw [eq] at e
    exact ⟨u,k,m,⟨floor,by omega,e,by simp⟩,ceiling⟩
  rw [Bool.eq_not_of_ne eq] at e
  exact ⟨k,b,⟨by omega,stop,e,by simp⟩,
    ⟨ceiling,by unfold k;omega,hit,by simp⟩,Nat.le_refl _⟩

/-- The extra pair of changes in front of j suffices. This is the
    key bound. It holds for all words, however many times they repeat. -/
theorem two_changes {L : List Bool} {J i t u j : Nat} {a : Bool}
    (len : L.length ≤ i + 2*J + 4) (here : L[i]? = some a)
    (first : move L false J i (!a) t) (second : move L false J t a u)
    (le : u ≤ j) (there : L[j]? = some a) : covers L J i j := by
  intro xs
  induction xs generalizing i t u j a with
  | nil => exact fun _ => True.intro
  | cons b xs ih =>
    rintro ⟨k,r,h⟩
    have lower := r.1
    by_cases eq : b=a
    · subst b
      exact ⟨i,stay here,ih len here first second (by omega) r.2.2.1 h⟩
    rw [Bool.eq_not_of_ne eq] at r ⊢
    have step : i < t := by
      have l := first.1
      have ne : i ≠ t := by
        intro e
        subst t
        have g := here.symm.trans first.2.2.1
        cases a <;> contradiction
      omega
    refine ⟨t,first,?_⟩
    have back : move L false J t (!(!a)) u := by simpa using second
    by_cases close : k ≤ t + 2*J
    · obtain ⟨v,w,f,g,p⟩ := relay back (by omega) r.2.2.1 close
      exact ih (by omega) first.2.2.1 f g p r.2.2.1 h
    exact last_two first.2.2.1 r.2.2.1 back (by omega) _ h

/-- Later positions dominate earlier ones inside a single run. -/
theorem block {L : List Bool} {J i j : Nat} {a : Bool}
    (le : i ≤ j) (same : ∀ k, i ≤ k → k ≤ j → L[k]? = some a) :
    covers L J j i := by
  intro xs
  induction xs generalizing i with
  | nil => exact fun _ => True.intro
  | cons b xs ih =>
    rintro ⟨k,r,h⟩
    obtain ⟨l,u,v,_⟩ := r
    by_cases next : k ≤ j
    · have e := (same j le (Nat.le_refl _)).trans ((same k l next).symm.trans v)
      exact ⟨j,stay e,ih next (fun z p q => same z (by omega) q) h⟩
    exact ⟨k,⟨by omega,by omega,v,by simp⟩,h⟩

end Mirror
