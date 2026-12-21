import Hints

/- The two clocks of one message. r is the zero-based turn where
   the current run began, and f counts changes in the whole message.
   The ending label is fixed. -/
namespace ClockPair
open Arrival Events
variable {k n : Nat}

def legal (n r f : Nat) := r≤n ∧ f≤r ∧ (f=0 → r=0)

theorem bounds (a : Fin k) (h : List (Fin k)) :
    legal h.length (since a h) (changes a h) := by
  induction h generalizing a with
  | nil => simp [legal,since,changes]
  | cons b h ih =>
    rw [since,changes,List.length_cons]
    by_cases e : a=b
    · subst b
      have g := ih a
      simp only [ite_true,Nat.add_zero] at *
      unfold legal at *
      omega
    rw [ite_eq_right (Ne.symm e),ite_eq_right e]
    have := bounded b h
    unfold legal
    omega

theorem all (hk : 2≤k) (a : Fin k) (n r f : Nat) :
    (∃ h : List (Fin k), h.length=n ∧ since a h=r ∧ changes a h=f) ↔ legal n r f := by
  constructor
  · rintro ⟨h,rfl,rfl,rfl⟩
    exact bounds a h
  rintro ⟨len,le,zero⟩
  cases f with
  | zero =>
    have z := zero rfl
    subst r
    exact ⟨List.replicate n a,List.length_replicate,
      by simpa [since] using repeat_start a n [],all_equal a n⟩
  | succ f =>
    let b := Counts.other hk a
    have ne : b ≠ a := Counts.changes hk a
    let early := List.replicate (r-(f+1)) b ++ zigzag hk b f
    obtain ⟨l,e⟩ := Events.zig hk b f
    have u : early.length+1=r := by
      unfold early
      rw [List.length_append,List.length_replicate,l]
      omega
    refine ⟨List.replicate (n-r) a ++ b::early,?_,?_,?_⟩
    · rw [List.length_append,List.length_replicate,List.length_cons]
      omega
    · rw [repeat_start,since,ite_eq_right ne]
      exact u
    rw [repeat_same,changes,ite_eq_right (Ne.symm ne)]
    unfold early
    rw [repeat_same,e]

end ClockPair
