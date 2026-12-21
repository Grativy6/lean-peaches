import Init

/- A track has one observable label at each ordered level. The pointer
   may stay or advance, never decrease. No upper bound on a jump yet.
   The next required label is supplied by the host as events arrive. -/
namespace Writer

variable {α : Type}

def Fits (track : List α) : Nat → List α → Prop
  | _, [] => True
  | i, q::qs => ∃ j, i ≤ j ∧ track[j]? = some q ∧ Fits track j qs

theorem earlier {track requests : List α} {i j : Nat} (le : i ≤ j)
    (h : Fits track j requests) : Fits track i requests := by
  cases requests with
  | nil => exact True.intro
  | cons a xs =>
    obtain ⟨k,p,v,s⟩ := h
    exact ⟨k,Nat.le_trans le p,v,s⟩

theorem duplicate (track : List α) (i : Nat) (a : α) (xs : List α) :
    Fits track i (a::a::xs) ↔ Fits track i (a::xs) := by
  constructor
  · rintro ⟨_,l,_,h⟩
    exact earlier l h
  · rintro ⟨j,h,v,ok⟩
    exact ⟨j,h,v,j,Nat.le_refl _,v,ok⟩

theorem cons_witness (track : List α) (a : α) (xs : List α) :
    (a::xs).Sublist track ↔
      ∃ j, track[j]? = some a ∧ xs.Sublist (track.drop (j+1)) := by
  induction track with
  | nil =>
    constructor
    · intro h
      have l := h.length_le
      simp at l
    · rintro ⟨i,g,_⟩
      simp at g
  | cons x rest ih =>
    rw [List.sublist_cons_iff]
    constructor
    · rintro (later|⟨tail,e,h⟩)
      · obtain ⟨j,q,h⟩ := ih.mp later
        exact ⟨j+1,by simpa using q,by simpa using h⟩
      · cases e
        exact ⟨0,rfl,by simpa using h⟩
    · rintro ⟨j,g,h⟩
      cases j with
      | zero =>
        have v : x=a := by simpa using g
        exact Or.inr ⟨xs,by rw [v],by simpa using h⟩
      | succ j => exact Or.inl (ih.mpr ⟨j,by simpa using g,by simpa using h⟩)

theorem drop_witness (track : List α) (i : Nat) (a : α) (xs : List α) :
    (a::xs).Sublist (track.drop i) ↔
      ∃ j, i ≤ j ∧ track[j]? = some a ∧ xs.Sublist (track.drop (j+1)) := by
  rw [cons_witness]
  constructor
  · rintro ⟨j,h,r⟩
    rw [List.getElem?_drop] at h
    rw [List.drop_drop,← Nat.add_assoc] at r
    exact ⟨i+j,by omega,h,r⟩
  · rintro ⟨j,k,h,r⟩
    refine ⟨j-i,?_,?_⟩
    · rwa [List.getElem?_drop,Nat.add_sub_of_le k]
    · rwa [List.drop_drop,← Nat.add_assoc,Nat.add_sub_of_le k]

variable [DecidableEq α]

/-- Only adjacent repeats are merged. A later return to the same
    label after a different one requires a fresh occurrence. -/
def squash : List α → List α
  | [] => []
  | x::xs => if xs.head? = some x then squash xs else x::squash xs

omit [DecidableEq α] in
theorem tail_step {track : List α} {j : Nat} {a : α} (e : track[j]? = some a)
    {xs : List α} (h : xs.head? ≠ some a) :
    Fits track j xs ↔ Fits track (j+1) xs := by
  refine ⟨?_,earlier (Nat.le_succ j)⟩
  cases xs with
  | nil => exact fun _ => True.intro
  | cons b ys =>
    rintro ⟨k,l,r,z⟩
    have diff : j ≠ k := by
      intro eq
      subst k
      exact h (r.symm.trans e)
    exact ⟨k,by omega,r,z⟩

/-- A proposed labeling works exactly when the sequence of successive
    changes occurs as a subsequence. This holds for any input length. -/
theorem common (track : List α) (i : Nat) (xs : List α) :
    Fits track i xs ↔ (squash xs).Sublist (track.drop i) := by
  induction xs generalizing i with
  | nil => exact iff_of_true True.intro (List.nil_sublist _)
  | cons a xs ih =>
    rw [squash]
    split
    · rename_i h
      cases xs with
      | nil => simp at h
      | cons b ys =>
        have u : b=a := by simpa using h
        subst b
        exact (duplicate track i a ys).trans (ih i)
    · rename_i h
      rw [drop_witness]
      constructor
      · rintro ⟨j,l,p,v⟩
        exact ⟨j,l,p,(ih _).mp ((tail_step p h).mp v)⟩
      · rintro ⟨j,l,p,v⟩
        exact ⟨j,l,p,(tail_step p h).mpr ((ih _).mpr v)⟩

def seek (track : List α) (i : Nat) (a : α) :=
  i + (track.drop i).findIdx (fun x => decide (x=a))

theorem minimal {track : List α} {i j : Nat} {a : α}
    (le : i ≤ j) (hit : track[j]? = some a) :
    i ≤ seek track i a ∧ seek track i a ≤ j ∧ track[seek track i a]? = some a := by
  let tail := track.drop i
  let n := tail.findIdx (fun x => decide (x=a))
  have q : tail[j-i]? = some a := by rw [show tail = track.drop i from rfl,List.getElem?_drop,
    Nat.add_sub_of_le le,hit]
  obtain ⟨k,b⟩ := List.getElem?_eq_some_iff.mp q
  have v : n ≤ j-i := by
    apply Nat.le_of_not_gt
    intro h
    have f := List.not_of_lt_findIdx (xs:=tail) (p:=fun x => decide (x=a))
      (show j-i<n by omega)
    simp [b] at f
  have l := Nat.lt_of_le_of_lt v k
  have w : tail[n] = a :=
    of_decide_eq_true (List.findIdx_getElem (xs:=tail) (p:=fun x => decide (x=a)) (w:=l))
  have c := List.getElem?_eq_some_iff.mpr (show ∃ e : n < tail.length, tail[n]'e = a from ⟨l,w⟩)
  unfold tail at c
  rw [List.getElem?_drop] at c
  change i ≤ i+n ∧ i+n ≤ j ∧ track[i+n]? = some a
  exact ⟨by omega,by omega,c⟩

def play (track : List α) : Nat → List α → Option Nat
  | i, [] => some i
  | i, a::xs =>
    let j := seek track i a
    if track[j]? = some a then play track j xs else none

theorem greedy (track : List α) (i : Nat) (xs : List α) :
    (∃ j, play track i xs = some j) ↔ Fits track i xs := by
  induction xs generalizing i with
  | nil => exact iff_of_true ⟨i,rfl⟩ True.intro
  | cons a xs ih =>
    constructor
    · rintro ⟨j,h⟩
      rw [play] at h
      dsimp only at h
      split at h
      · rename_i ok
        exact ⟨_,Nat.le_add_right _ _,ok,(ih _).mp ⟨j,h⟩⟩
      · contradiction
    · rintro ⟨k,l,p,g⟩
      obtain ⟨_,q,h⟩ := minimal l p
      obtain ⟨j,m⟩ := (ih _).mpr (earlier q g)
      exact ⟨j,by simp [play,h,m]⟩

theorem family (track : List α) (allowed : List α → Prop) :
    (∀ xs, allowed xs → ∃ j, play track 0 xs = some j) ↔
    (∀ xs, allowed xs → (squash xs).Sublist track) := by
  simp only [greedy,common,List.drop_zero]

end Writer
