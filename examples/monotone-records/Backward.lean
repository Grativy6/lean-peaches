import Stride

/- Fill a finite table backwards. Each cell sees only strictly
   later cells. At and before its own address it sees the default. -/
namespace Backward

variable {β : Type}

def above (v : β) (i : Nat) (t : Nat → β) (j : Nat) : β :=
  if i<j then t j else v

def fetch (v : β) (base : Nat) (xs : List β) (j : Nat) : β :=
  if j<base then v else (xs[j-base]?).getD v

def build (v : β) (f : Nat → (Nat → β) → β) (i : Nat) : Nat → List β
  | 0 => []
  | r+1 =>
    let rest := build v f (i+1) r
    f i (above v i (fetch v (i+1) rest)) :: rest

def fill (v : β) (f : Nat → (Nat → β) → β) (i r : Nat) :=
  fetch v i (build v f i r)

theorem head (v : β) (f : Nat → (Nat → β) → β) (i r : Nat) :
    fill v f i (r+1) i = f i (above v i (fill v f (i+1) r)) := by
  simp [fill,build,fetch]

theorem later {i j : Nat} (v : β) (f : Nat → (Nat → β) → β) (r : Nat) (h : i<j) :
    fill v f i (r+1) j = fill v f (i+1) r j := by
  unfold fill
  rw [fetch,build,ite_eq_right (by omega),show j-i=j-(i+1)+1 by omega]
  rw [List.getElem?_cons_succ]
  symm
  rw [fetch,ite_eq_right (by omega)]

theorem fixed {i k r} (v : β) (f : Nat → (Nat → β) → β)
    (l : i ≤ k) (h : k < i+r) :
    fill v f i r k = f k (above v k (fill v f i r)) := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    have cut : above v k (fill v f i (r+1)) = above v k (fill v f (i+1) r) := by
      funext j
      by_cases e : k < j
      · simp only [above,ite_eq_left e,later v f r (show i<j by omega)]
      simp [above,e]
    rw [cut]
    by_cases eq : k=i
    · subst k
      exact head v f i r
    rw [later v f r (show i<k by omega)]
    exact ih (by omega) (by omega)

open Stride

variable {α : Type} [DecidableEq α]

def choices (L : List α) (s : Bool) (J i : Nat) (a : α) :=
  (List.range L.length).filter fun j =>
    decide (i ≤ j ∧ j ≤ i+J ∧ L[j]? = some a ∧
      (s=true → L[i]? = some a → j=i))

theorem member {L : List α} {s J i a j} :
    j ∈ choices L s J i a ↔ move L s J i a j := by
  simp only [choices,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun m => ⟨reachable_label m,m⟩⟩

end Backward
