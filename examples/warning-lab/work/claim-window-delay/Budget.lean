import FirstChange
namespace Window.Delay
open Window.Narrow Finset

noncomputable def available (k d : ℕ) := ∑ r ∈ range (2^d), room k d r

theorem descending (k d : ℕ) : available k (d+1) ≤ available k d := by
  rw [available,pow_succ,mul_two,sum_range_add,←sum_add_distrib]
  exact sum_le_sum fun r _ => by simpa only [add_comm (2^d) r] using trade k d r

theorem at_most (k d : ℕ) : available k d ≤ k := by
  induction d with
  | zero => simp [available,headroom]
  | succ d ih => exact (descending k d).trans ih

theorem charges {k d : ℕ} {s : Finset ℕ} (h : ∀ r∈s, r<2^d) :
    ∑ r∈s, delay k d r ≤ available k d := by
  apply (sum_le_sum (g:=room k d) (fun r _ => price_one k d r)).trans
  exact sum_le_sum_of_subset fun r a => mem_range.mpr (h r a)

def spent (k d : ℕ) := ((active k d).map (delay k d)).sum

theorem price {k : ℕ} (hk : 0<k) (d : ℕ) : spent k d ≤ available k d := by
  rw [spent,←List.sum_toFinset _ (distinct hk d)]
  exact charges fun _ h => active_lt hk (List.mem_toFinset.mp h)

theorem budget {k : ℕ} (hk : 0<k) (d : ℕ) : spent k d ≤ k :=
  (price hk d).trans (at_most k d)

theorem cost_positive {k d r : ℕ} (hk : 0<k) (h : r∈active k d) : 1≤delay k d r :=
  (positive_iff (active_lt hk h)).mpr ((active_iff hk _ _).mp h)

theorem at_least {k d : ℕ} (hk : 0<k) (s : Finset ℕ) (m : ∀ r∈s, r∈active k d) :
    s.card ≤ ∑ r∈s, delay k d r := by
  simpa using (sum_le_sum (s:=s) (f:=fun _ => 1) (g:=delay k d)
    fun r h => cost_positive hk (m r h))

theorem one_block {k d r : ℕ} (hk : 0<k) (h : r∈active k d) :
    (active k d).length + delay k d r ≤ spent k d + 1 := by
  have m := List.mem_toFinset.mpr h
  have l := at_least (d:=d) hk ((active k d).toFinset.erase r)
    (fun _ a => List.mem_toFinset.mp (mem_of_mem_erase a))
  have t := sum_erase_add _ (delay k d) m
  rw [List.sum_toFinset _ (distinct hk d)] at t
  rw [card_erase_of_mem m,List.toFinset_card_of_nodup (distinct hk d)] at l
  change _ + _ ≤ ((active k d).map (fun x => delay k d x)).sum + 1
  omega

theorem no_hidden {k d : ℕ} (hk : 0<k) (all : (active k d).length=k)
    {r : ℕ} (h : r∈active k d) : zeros k (r+2^d) ≠ zeros k r := by
  rw [←immediate]
  have := one_block hk h
  have := cost_positive hk h
  have := budget hk d
  omega

def hidden (k d : ℕ) :=
  (active k d).filter (fun r => zeros k (r+2^d) == zeros k r)

theorem hidden_bound {k : ℕ} (hk : 0<k) (d : ℕ) :
    (active k d).length+(hidden k d).length ≤ spent k d := by
  let p := fun r => zeros k (r+2^d) == zeros k r
  have bound (s : List ℕ) (h : ∀ r∈s, r∈active k d) :
      s.length + (s.filter p).length ≤ (s.map (delay k d)).sum := by
    induction s with
    | nil => simp
    | cons r rs ih =>
      have a := cost_positive hk (h r (by simp))
      have b := ih (fun x t => h x (List.mem_cons_of_mem _ t))
      rw [List.filter_cons,List.length_cons,List.map_cons,List.sum_cons]
      split
      · rename_i yes
        have ne : delay k d r ≠ 1 := fun eq => (immediate _ _ _).mp eq (beq_iff_eq.mp yes)
        rw [List.length_cons]
        omega
      · omega
  exact bound _ fun _ h => h

end Window.Delay
