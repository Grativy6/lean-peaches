import Finder

/- Run the recurrence without recursive re-evaluation. Rows contain the
   inclusive sums M(n,k), including the saturated part of each row. -/
namespace Window.Search
open Window.K Window.Warning

def start (cap : Nat) := Array.replicate (cap+1) 1

def advance (cap : Nat) (r : Array Nat) : Array Nat :=
  Array.ofFn fun i : Fin (cap+1) =>
    if i.val = 0 then 1 else (r[i.val]?.getD 0) + (r[i.val-1]?.getD 0)

def line (cap : Nat) : Nat → Array Nat
  | 0 => start cap
  | n+1 => advance cap (line cap n)

theorem entry (cap n k : Nat) (h : k ≤ cap) :
    (line cap n)[k]? = some (ways n k) := by
  induction n generalizing k with
  | zero => simp [line,start,ways,show k<cap+1 by omega]
  | succ n ih =>
    have hj : k<cap+1 := by omega
    rw [line,advance,Array.getElem?_ofFn,dite_eq_left hj]
    simp only [ih k h, ih (k-1) (by omega),Option.getD_some]
    cases k <;> simp [ways]

def keep (x : Nat) : Bool := decide (x = 2^width x)

def hitsAt (n : Nat) (r : Array Nat) :=
  (List.range n).filter fun k => keep (r[k]?.getD 0)

theorem keep_iff (n k : Nat) : keep (ways n k) = true ↔ ∃ b : Nat, ways n k = 2^b := by
  rw [keep,decide_eq_true_eq]
  constructor
  · intro h; exact ⟨_,h⟩
  · rintro ⟨b,h⟩
    have e := no_violation_possible b b (Nat.le_refl _)
    rw [e.1] at e
    rw [h,e.2]

theorem row_exact (cap n k : Nat) (le : n ≤ cap) :
    k ∈ hitsAt n (line cap n) ↔ Extra n k := by
  rw [hitsAt, List.mem_filter, List.mem_range, power_iff]
  by_cases h : k<n
  · rw [entry cap n k (by omega)]
    simp only [Option.getD_some,keep_iff]
  · simp [h]

-- The first part of the accumulator is the current row. This gives
-- a stream of results with one application of advance per run count.
def collect (cap : Nat) : Nat → Array Nat × List (Nat × Nat)
  | 0 => (start cap,[])
  | n+1 =>
    let prior := collect cap n
    let here := advance cap prior.1
    (here, (hitsAt (n+1) here).map (fun k => (n+1,k)) ++ prior.2)

theorem sweep_exact (cap m : Nat) (le : m ≤ cap) :
    (collect cap m).1 = line cap m ∧
    ∀ n k, (n,k) ∈ (collect cap m).2 ↔ n ≤ m ∧ Extra n k := by
  induction m with
  | zero =>
    refine ⟨rfl,?_⟩
    intro n k
    exact iff_of_false List.not_mem_nil (fun e =>
      (Nat.not_lt_zero k) (Nat.lt_of_lt_of_le ((power_iff n k).mp e.2).1 e.1))
  | succ m ih =>
    obtain ⟨prev,earlier⟩ := ih (by omega)
    have step : advance cap (line cap m) = line cap (m+1) := rfl
    refine ⟨by simp only [collect,prev,step],?_⟩
    intro n k
    simp only [collect,prev,step,List.mem_append,List.mem_map,Prod.mk.injEq,earlier]
    by_cases eq : m+1=n
    · subst n
      simp [row_exact cap (m+1) _ le]
    · have iff : n≤m+1 ↔ n≤m := by omega
      simp [eq,iff]

end Window.Search

#print axioms Window.Search.entry
#print axioms Window.Search.keep_iff
#print axioms Window.Search.row_exact
#print axioms Window.Search.sweep_exact
