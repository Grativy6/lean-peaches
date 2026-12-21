import Stride

/- Even the length of the entire word may be disclosed for free.
   A d-preview of the tail gives d further labels beyond the present one.
   An obstruction at the first decision already defeats any live writer. -/
namespace Preview
open Stride

variable {α : Type}

def start (L : List α) (s : Bool) (J : Nat) (a : α) (xs : List α) (j : Nat) :=
  move L s J 0 a j ∧ reachable L s J j xs

def knows (L : List α) (s : Bool) (J d : Nat) :=
  ∃ pick : α → List α → Nat → Nat, ∀ a xs, reachable L s J 0 (a::xs) →
    start L s J a xs (pick a (xs.take d) xs.length)

/-- A pair of indistinguishable observations with disjoint legal
    first moves kills even a first-step-only reader. -/
theorem obstruction {L : List α} {s J d} {a : α} {xs ys : List α}
    (p : reachable L s J 0 (a::xs)) (q : reachable L s J 0 (a::ys))
    (view : xs.take d=ys.take d) (size : xs.length=ys.length)
    (incompat : ∀ j, start L s J a xs j → start L s J a ys j → False) :
    ¬ knows L s J d := by
  rintro ⟨r,h⟩
  have w := h a xs p
  rw [view,size] at w
  exact incompat _ w (h a ys q)

theorem causal_preview {L : List α} {s J} (h : causal L s J) (d : Nat) :
    knows L s J d := by
  obtain ⟨r,v⟩ := h
  refine ⟨fun a _ _ => r [] 0 a,?_⟩
  intro a xs h
  have e := v (a::xs) h
  exact ⟨e.1,sound e.2⟩

theorem wait_here {L : List α} {i J s} {a : α} {xs : List α} (n : Nat)
    (hit : L[i]? = some a) (p : reachable L s J i xs) :
    reachable L s J i (List.replicate n a ++ xs) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ⟨i,stay hit,ih⟩

theorem throughout {L : List α} {J s} {a : α} {xs : List α} (n : Nat) {P : Nat → Prop}
    (closed : ∀ i j, P i → move L s J i a j → P j)
    (impossible : ∀ j, P j → ¬ reachable L s J j xs) :
    ∀ i, P i → ¬ reachable L s J i (List.replicate n a ++ xs) := by
  induction n with
  | zero => exact impossible
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    rintro i h ⟨j,r,p⟩
    exact ih j (closed i j h r) p

theorem same_view {d n : Nat} {a : α} (p : d ≤ n) (xs ys : List α) :
    (List.replicate n a ++ xs).take d = (List.replicate n a ++ ys).take d := by
  have h : d ≤ (List.replicate n a).length := by simpa
  rw [List.take_append_of_le_length h,List.take_append_of_le_length h]

end Preview
