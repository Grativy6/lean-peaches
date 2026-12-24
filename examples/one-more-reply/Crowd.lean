import Door

namespace OneMore.Crowd

/-! Keep the same people and the same answer values at both deadlines.
Each occurrence in the list counts as a person, including repeated values. -/

def stay (d V : Nat) : Nat := if d < V then d else 0

variable {d e m : Nat} {vs : List Nat}

/-- Choose the earliest optimal departure. A tie at V = d goes to staying out. -/
theorem stay_optimal (delay : 0 < d) (V k : Nat) :
    Door.payoff V d 0 k ≤ Door.payoff V d 0 (stay d V) ∧
    (Door.payoff V d 0 k = Door.payoff V d 0 (stay d V) → stay d V ≤ k) := by
  unfold stay
  split
  · rename_i worth
    by_cases h : k = d
    · simp [h]
    have := (Door.voluntary_entry delay worth).2 k h
    omega
  · simp only [Door.payoff, Nat.zero_add, ite_eq_right (Nat.not_le.mpr delay)]
    split <;> omega

/-- Natural subtraction records zero for those who decline. -/
theorem payoff_at_stay (d V : Nat) :
    Door.payoff V d 0 (stay d V) = ((V - d : Nat) : Int) := by
  simp only [Door.payoff, stay, Nat.zero_add]
  repeat' split
  all_goals omega

def turns (d : Nat) (vs : List Nat) : Nat := (vs.map (stay d)).sum
def net (d : Nat) (vs : List Nat) : Nat := (vs.map (· - d)).sum
def dropouts (d e : Nat) (vs : List Nat) : List Nat :=
  vs.filter fun V => decide (d < V ∧ V ≤ e)

/-- Adding back time costs recovers the full value of delivered answers.
Only people who stop entering lose that full value. -/
theorem balance (later : d < e) (vs : List Nat) :
    net d vs + turns d vs = net e vs + turns e vs + (dropouts d e vs).sum := by
  induction vs with
  | nil => rfl
  | cons V vs ih =>
    unfold net turns dropouts at *
    simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq]
    split <;> simp only [stay, List.sum_cons]
    repeat' split
    all_goals omega

private theorem zero_iff_empty (d e : Nat) (vs : List Nat) :
    (dropouts d e vs).sum = 0 ↔ dropouts d e vs = [] := by
  induction vs with
  | nil => simp [dropouts]
  | cons V vs ih =>
    simp only [dropouts, List.filter_cons, decide_eq_true_eq]
    split
    · simp only [List.sum_cons, List.cons_ne_nil, iff_false]
      omega
    · exact ih

/-- Each extra turn costs at least one unit of total net value. The bound
is exact precisely when everyone who entered before still enters. -/
theorem net_loss (later : d < e) (gain : turns e vs = turns d vs + m) :
    net e vs + m ≤ net d vs ∧
    (net d vs = net e vs + m ↔ dropouts d e vs = []) := by
  have := balance later vs
  rw [← zero_iff_empty]
  omega

/-- The first person leaves. The second alone spends more time than both used to. -/
theorem one_leaves : turns 1 [2, 5] = 2 ∧ turns 3 [2, 5] = 3 ∧ dropouts 1 3 [2, 5] = [2] ∧
    net 1 [2, 5] = 5 ∧ net 3 [2, 5] = 2 := by decide

end OneMore.Crowd
