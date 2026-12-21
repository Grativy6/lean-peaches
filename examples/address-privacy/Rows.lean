import Numbering

/- Each row certifies counts for every total through the largest
   one required. A new row uses only certified entries in its preceding
   row. No machine-sized integer or native proof reduction. -/
namespace Rows
open Bins

def holds (cap k : Nat) (xs : List Nat) :=
  ∀ t, t<xs.length → xs[t]? = some (ways cap k t)

def table (inputs : List Nat) (cap : Nat) :=
  (List.range inputs.length).map fun t =>
    cut (fun i => if i ≤ t then (inputs[t-i]?).getD 0 else 0) (cap+1)

theorem use_row {cap k} {xs ys : List Nat} (h : holds cap k xs)
    (e : table xs cap = ys) : holds cap (k+1) ys := by
  subst ys
  intro t len
  simp only [table,List.length_map,List.length_range] at len
  rw [table,List.getElem?_map,List.getElem?_range len]
  have g : (fun i => if i ≤ t then (xs[t-i]?).getD 0 else 0) = width cap k t := by
    funext i
    unfold width
    by_cases l : i ≤ t
    · simp [l,h _ (show t-i < xs.length by omega)]
    simp [l]
  simp only [Option.map,g,next]

theorem seed (cap n : Nat) : holds cap 0 (1::List.replicate n 0) := by
  intro t h
  cases t with
  | zero => rfl
  | succ t =>
    simp only [List.length_cons,List.length_replicate] at h
    simp [ways,show t<n by omega]

end Rows
