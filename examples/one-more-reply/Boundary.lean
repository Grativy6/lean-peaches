import Twins

/-!
# Where the one-bit test breaks

In both experiments swap the last two replies, then the first two.
Even recording the two edited locations, the old and new stop, the
old score and the full unordered inventory leaves the sign open.
-/
namespace OneMore.Boundary
open OneMore.Swap OneMore.Twins

/-- Reversing the exchange restores all prefix benefits. -/
theorem undo (f : Feed) (i : Nat) : swap (swap f i) i = f := by
  funext t
  by_cases h : t = i+1
  · subst t
    simp only [swap, gain]
    simp
    omega
  rw [unchanged h, unchanged h]

/-- Moving an adjacent pair wholly within the inventory preserves its multiset. -/
theorem preserve (f : Feed) {i n : Nat} (hi : i < n) :
    (stock n (swap f i)).Perm (stock n f) := by
  have decomp : List.range (n+1) =
      (List.range i ++ [i,i+1]) ++ (List.range (n-1-i)).map (fun j => i+2+j) := by
    rw [show n+1 = i+2+(n-1-i) by omega, List.range_add]
    simp [List.range_succ, List.append_assoc]
  have front : (List.range i).map (gain (swap f i)) = (List.range i).map (gain f) := by
    apply List.map_congr_left
    intro j hj
    have := List.mem_range.mp hj
    exact same_replies (by omega) (by omega)
  have back : ((List.range (n-1-i)).map (fun j => i+2+j)).map (gain (swap f i)) =
      ((List.range (n-1-i)).map (fun j => i+2+j)).map (gain f) := by
    apply List.map_congr_left
    intro j hj
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj
    exact same_replies (by omega) (by omega)
  unfold stock
  rw [decomp]
  simp only [List.map_append, front, back, List.map_cons, List.map_nil, moved_up, moved_down]
  exact ((List.Perm.swap _ _ []).append_left _).append_right _

def start (n : Nat) (p : Bool) : Feed :=
  if p then before n true else swap (before n false) (n-1)

def both (n : Nat) (f : Feed) : Feed := swap (swap f (n-1)) 0

variable {n : Nat}

theorem equal_inventory (k : Nat) :
    (stock (k+3) (start (k+3) false)).Perm (stock (k+3) (start (k+3) true)) :=
  (preserve (before (k+3) false) (i:=k+3-1) (n:=k+3) (by omega)).trans (same_stock k)

theorem start_valid (hn : 3 ≤ n) (p : Bool) : Valid (start n p) := by
  cases p
  · exact valid_swap (valid hn false) _
  · exact valid hn true

theorem two_swaps (hn : 3 ≤ n) (p : Bool) :
    Best (net 4 (start n p)) 1 ∧ net 4 (start n p) 1 = 2 ∧
    Best (net 4 (both n (start n p))) n ∧
    net 4 (both n (start n p)) n = (if p then 3 else 1) := by
  have endpos : n-1+1 = n := by omega
  cases p
  · change Best (net 4 (swap (before n false) (n-1))) 1 ∧
      net 4 (swap (before n false) (n-1)) 1 = 2 ∧ _
    rw [unchanged_net (show 1 ≠ n-1+1 by omega)]
    refine ⟨?_, (old_best hn false).2, ?_⟩
    · intro j hj
      rw [unchanged_net (show 1 ≠ n-1+1 by omega)]
      by_cases eq : j = n
      · subst j
        rw [(old_best hn false).2]
        simp [net, swap, gain, before, endpos, show n-1 ≠ 0 by omega, show n-1 ≠ 1 by omega,
          show n-1 < n by omega, show n ≠ 1 by omega, show n ≠ 0 by omega]
        omega
      rw [unchanged_net (show j ≠ n-1+1 by omega)]
      exact (old_best hn false).1 j hj
    · simp only [both, start, Bool.false_eq_true, ite_false, undo]
      exact new_best hn false
  · refine ⟨(old_best hn true).1, (old_best hn true).2, ?_⟩
    change Best (net 4 (swap (after n true) 0)) n ∧ net 4 (swap (after n true) 0) n = 3
    have eq : n ≠ 0+1 := by omega
    refine ⟨?_, (unchanged_net eq).trans (new_best hn true).2⟩
    intro j hj
    rw [unchanged_net eq]
    by_cases h : j = 1
    · subst j
      rw [(new_best hn true).2]
      simp [net, swap, gain, after, slot, before, endpos,
        show 0 ≠ n by omega, show 1 ≠ n by omega, show 2 ≠ n by omega, show 2 < n by omega]
    rw [unchanged_net (show j ≠ 0+1 from h)]
    exact (new_best hn true).1 j hj

/-- Even knowing the precise edit script in this family, the same answer
cannot work for both hidden orders. -/
theorem two_ambiguous (hn : 3 ≤ n) :
    ¬ ∃ guess : Bool, ∀ p, (guess = true ↔
      net 4 (both n (start n p)) n < net 4 (start n p) 1) := by
  rintro ⟨guess, h⟩
  have a := h false
  have b := h true
  rw [(two_swaps hn false).2.2.2, (two_swaps hn false).2.1] at a
  rw [(two_swaps hn true).2.2.2, (two_swaps hn true).2.1] at b
  exact (by decide : ¬ (3 : Int) < 2) (b.mp (a.mpr (by decide)))

/-- Drop strictness instead. Even the earliest optimal stop can change
without any welfare change. Reply values 6,1,7 at cost four become 1,6,7. -/
def tie (t : Nat) : Int := if t=0 then 0 else if t=1 then 6 else if t=2 then 7 else 14

def Earliest (u : Feed) (a : Nat) : Prop :=
  ∀ t, u t ≤ u a ∧ (u t = u a → a ≤ t)

theorem tie_breaks_direction : Earliest (net 4 tie) 1 ∧
    Earliest (net 4 (swap tie 0)) 3 ∧ net 4 tie 1 = net 4 (swap tie 0) 3 := by
  refine ⟨?_, ?_, rfl⟩
  all_goals intro t
  all_goals simp [net, swap, gain, tie]
  all_goals repeat' split
  all_goals omega

end OneMore.Boundary
