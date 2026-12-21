import Direction

/- For the block writer, a public label and the turn at which its
   current uninterrupted run began suffice to reproduce the address.
   Time is zero based. Histories list the latest request first. -/
namespace Arrival
open Blocks
variable {k n : Nat}

def since (a : Fin k) : List (Fin k) → Nat
  | [] => 0
  | b::h => if b=a then since a h else h.length+1

theorem index (a : Fin k) (h : List (Fin k)) : since a h ≤ h.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons b h ih =>
    rw [since,List.length_cons]
    split <;> omega

theorem value (B : Layout k n) (a : Fin k) (h : List (Fin k)) :
    Print.emit B (a::h) = B.site (since a h) a := by
  induction h with
  | nil => simp [Print.emit,since]
  | cons b h ih =>
    by_cases e : b=a
    · subst b
      rw [Print.emit,List.head?_cons,ite_eq_left rfl,since,ite_eq_left rfl]
      exact ih
    rw [Print.emit,ite_eq_right (by simpa using e),since,ite_eq_right e,List.length_cons]

theorem repeat_start (a : Fin k) (r : Nat) (h : List (Fin k)) :
    since a (List.replicate r a ++ h)=since a h := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ,List.cons_append,since,ite_eq_left rfl,ih]

def witness (hk : 2≤k) (a : Fin k) (n i : Nat) :=
  List.replicate (n-i) a ++ List.replicate i (Counts.other hk a)

theorem test_pair (hk : 2≤k) (a : Fin k) {i n : Nat} (h : i≤n) :
    (witness hk a n i).length=n ∧ since a (witness hk a n i)=i := by
  constructor
  · simp only [witness,List.length_append,List.length_replicate]
    omega
  rw [witness,repeat_start]
  cases i with
  | zero => rfl
  | succ i =>
    rw [List.replicate_succ,since,ite_eq_right (Counts.changes hk a),List.length_replicate]

theorem neighbor (B : Layout k n) (a : Fin k) {i} (h : i<n) :
    B.site i a=B.site (i+1) a ↔ B.edge i=a := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro ne
    exact Nat.ne_of_lt (rises B h (Ne.symm ne)) e
  · intro e
    subst a
    exact (B.contact i h).symm

theorem compare (B : Layout k n) (a : Fin k) {i j}
    (le : i≤j) (h : j≤n) :
    B.site i a=B.site j a ↔ ∀ t, i≤t → t<j → B.edge t=a := by
  constructor
  · intro e t l r
    have p : B.site i a ≤ B.site t a := by
      by_cases eq : i=t
      · subst t;exact Nat.le_refl _
      exact crosses B (by omega) (by omega) a a
    have q : B.site (t+1) a ≤ B.site j a := by
      by_cases eq : t+1=j
      · rw [eq];exact Nat.le_refl _
      exact crosses B (by omega) h a a
    have z := ordered B (t:=t) (by omega) a a
    exact (neighbor B a (by omega)).mp (by omega)
  · intro g
    induction j with
    | zero =>
      have e : i=0 := by omega
      subst i
      rfl
    | succ j ih =>
      by_cases eq : i=j+1
      · rw [eq]
      exact (ih (by omega) (by omega) (fun t u v => g t u (by omega))).trans
        ((neighbor _ _ (by omega)).mpr (g j (by omega) (by omega)))

end Arrival
