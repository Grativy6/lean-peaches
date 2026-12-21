import Writer

/- Positions are zero based. The initial position is already present.
   Every arriving label must be readable immediately. A move goes
   forward by at most J. Frozen repeats cannot move at all. -/
namespace Stride

variable {α : Type}

def move (track : List α) (frozen : Bool) (J i : Nat) (a : α) (j : Nat) : Prop :=
  i ≤ j ∧ j ≤ i+J ∧ track[j]? = some a ∧
  (frozen = true → track[i]? = some a → j=i)

def reachable (L : List α) (s : Bool) (J : Nat) : Nat → List α → Prop
  | _,[] => True
  | i,a::xs => ∃ j, move L s J i a j ∧ reachable L s J j xs

/-- A deterministic writer may remember the entire past and its
    current position. It sees the present request, not future ones. -/
abbrev Rule (α : Type) := List α → Nat → α → Nat

def follows (L : List α) (s : Bool) (J : Nat) (r : Rule α) :
    List α → Nat → List α → Prop
  | _,_,[] => True
  | prior,i,a::xs => move L s J i a (r prior i a) ∧
      follows L s J r (prior++[a]) (r prior i a) xs

def universal (L : List α) (s : Bool) (J : Nat) (r : Rule α) :=
  ∀ prior i xs, reachable L s J i xs → follows L s J r prior i xs

def causal (L : List α) (s : Bool) (J : Nat) :=
  ∃ r : Rule α, ∀ xs, reachable L s J 0 xs → follows L s J r [] 0 xs

def offset (s : Bool) : Nat := if s then 1 else 0

theorem sound {L : List α} {s J} {r : Rule α} {prior i xs}
    (run : follows L s J r prior i xs) : reachable L s J i xs := by
  induction xs generalizing i prior with
  | nil => exact True.intro
  | cons a xs ih => exact ⟨_,run.1,ih run.2⟩

theorem causal_of {L : List α} {s J} {r : Rule α} (h : universal L s J r) :
    causal L s J := ⟨r,h [] 0⟩

theorem reachable_label {L : List α} {s J i j} {a : α} (h : move L s J i a j) :
    j < L.length := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h.2.2.1
  exact lt

theorem stay {L : List α} {s : Bool} {J i} {a : α} (h : L[i]? = some a) :
    move L s J i a i := ⟨Nat.le_refl _,by omega,h,fun _ _ => rfl⟩

/-- Among two adjacent occurrences of the same label, the later one
    can handle every continuation the earlier one could handle. -/
theorem adjacent {L : List α} {s J i j} (le : i ≤ j) (close : j ≤ i+1)
    (same : L[i]? = L[j]?) {xs : List α} (p : reachable L s J i xs) :
    reachable L s J j xs := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih =>
    obtain ⟨z,⟨l,u,hit,fr⟩,q⟩ := p
    by_cases eq : z=i
    · subst z
      exact ⟨j,stay (same.symm.trans hit),ih q⟩
    exact ⟨z,⟨by omega,by omega,hit,fun fixed st => (eq (fr fixed (same.trans st))).elim⟩,q⟩

theorem small_choices {L : List α} {s J i j k} {a : α}
    (room : J ≤ 1+offset s) (x : move L s J i a j) (y : move L s J i a k) :
    k ≤ j+1 := by
  have p := x.1
  have q := y.2.1
  cases s with
  | false => simp [offset] at room;omega
  | true =>
    simp [offset] at room
    by_cases eq : j=i
    · subst j
      have e := y.2.2.2 rfl x.2.2.1
      omega
    omega

variable [DecidableEq α]

/-- For small strides there are only the current and next two
    positions to consider. A forced repeat takes priority. -/
def latest (L : List α) (s : Bool) (J : Nat) (_prior : List α) (i : Nat) (a : α) :=
  if s = true ∧ L[i]? = some a then i
  else if 2 ≤ J ∧ L[i+2]? = some a then i+2
  else if 1 ≤ J ∧ L[i+1]? = some a then i+1
  else i

theorem latest_choice {L : List α} {s J i j} {a : α}
    (room : J ≤ 1+offset s) (prior : List α) (x : move L s J i a j) :
    move L s J i a (latest L s J prior i a) ∧ j ≤ latest L s J prior i a := by
  have two : J ≤ 2 := by cases s <;> simp [offset] at room <;> omega
  obtain ⟨l,u,hit,fr⟩ := x
  unfold latest
  split
  · rename_i h
    exact ⟨stay h.2,Nat.le_of_eq (fr h.1 h.2)⟩
  · rename_i f
    split
    · rename_i h
      exact ⟨⟨by omega,by omega,h.2,fun hs y => (f ⟨hs,y⟩).elim⟩,by omega⟩
    · rename_i w
      have ne : j ≠ i+2 := by
        intro eq
        exact w ⟨by omega,by rwa [← eq]⟩
      split
      · rename_i h
        exact ⟨⟨by omega,by omega,h.2,fun hs y => (f ⟨hs,y⟩).elim⟩,by omega⟩
      · rename_i g
        have ne' : j ≠ i+1 := by
          intro eq
          exact g ⟨by omega,by rwa [← eq]⟩
        have e : j=i := by omega
        subst j
        exact ⟨stay hit,Nat.le_refl _⟩

theorem small (L : List α) {s : Bool} {J} (room : J ≤ 1+offset s) :
    universal L s J (latest L s J) := by
  intro prior i xs p
  induction xs generalizing prior i with
  | nil => exact True.intro
  | cons a xs ih =>
    obtain ⟨j,old,r⟩ := p
    obtain ⟨new,le⟩ := latest_choice room prior old
    have eq := old.2.2.1.trans new.2.2.1.symm
    exact ⟨new,ih _ _ (adjacent le (small_choices room old new) eq r)⟩

omit [DecidableEq α] in
/-- If the track is short, the first changed write leaves enough
    stride to reach the whole remaining track on the next write. -/
theorem reach_tail {L : List α} {s J i j} (le : i ≤ j) (size : L.length ≤ i+J+1)
    {xs : List α} (p : reachable L s J j xs) : reachable L s J i xs := by
  induction xs generalizing i j with
  | nil => exact True.intro
  | cons a xs ih =>
    obtain ⟨k,q,h⟩ := p
    by_cases forced : s = true ∧ L[i]? = some a
    · exact ⟨i,stay forced.2,ih (Nat.le_trans le q.1) size h⟩
    have l := reachable_label q
    exact ⟨k,⟨Nat.le_trans le q.1,by omega,q.2.2.1,fun u v => (forced ⟨u,v⟩).elim⟩,h⟩

def earliest (L : List α) : Rule α := fun _ i a => Writer.seek L i a

theorem short (L : List α) {s : Bool} {J} (size : L.length ≤ J+1+offset s) :
    universal L s J (earliest L) := by
  intro prior i xs p
  induction xs generalizing prior i with
  | nil => exact True.intro
  | cons a xs ih =>
    obtain ⟨j,old,r⟩ := p
    obtain ⟨l,k,hit⟩ := Writer.minimal old.1 old.2.2.1
    have step : move L s J i a (Writer.seek L i a) := by
      refine ⟨l,Nat.le_trans k old.2.1,hit,?_⟩
      intro f h
      exact Nat.le_antisymm (Nat.le_trans k (Nat.le_of_eq (old.2.2.2 f h))) l
    refine ⟨step,ih _ _ ?_⟩
    by_cases eq : Writer.seek L i a = j
    · change reachable L s J (Writer.seek L i a) xs
      rwa [eq]
    apply reach_tail k _ r
    cases s with
    | false => simp [offset] at size;omega
    | true =>
      simp [offset] at size
      have ne : Writer.seek L i a ≠ i := by
        intro e
        have h : L[i]? = some a := by rw [← e]; exact hit
        exact eq (e.trans (old.2.2.2 rfl h).symm)
      omega

end Stride
