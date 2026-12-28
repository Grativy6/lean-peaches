import Swap

/-!
# One More Reply

Let n = 3 + k. A visit costs four points per reply. Both experiments
have exactly the same stock. From left to right the two original orders are

* false     6, 1, then k fours, then 6, 3
* true      6, 3, then k fours, then 1, 6

In the first, exchange the opening pair. In the second, exchange the
last pair. All four feeds end after n+1 replies. Reading farther earns zero.
-/
namespace OneMore.Twins
open OneMore.Swap

/-- Cumulative benefit. The two rows have the same total. -/
def before (n : Nat) (p : Bool) (t : Nat) : Int :=
  if t = 0 then 0 else if t = 1 then 6
  else if t < n then 4 * (t : Int) + (if p then 1 else -1)
  else if t = n then 4 * (n : Int) + (if p then -2 else 1)
  else 4 * ((n : Int) + 1)

def slot (n : Nat) (p : Bool) : Nat := if p then n-1 else 0

def after (n : Nat) (p : Bool) : Feed := swap (before n p) (slot n p)

def stock (n : Nat) (f : Feed) : List Int := (List.range (n+1)).map (gain f)

variable {n : Nat}

theorem valid (hn : 3 ≤ n) (p : Bool) : Valid (before n p) := by
  refine ⟨rfl, ?_⟩
  intro t
  cases p <;> simp [before]
  all_goals repeat' split
  all_goals omega

theorem after_valid (hn : 3 ≤ n) (p : Bool) : Valid (after n p) :=
  valid_swap (valid hn p) _

theorem same_total (hn : 3 ≤ n) (p : Bool) (t : Nat) (ht : n < t) :
    before n p t = 4 * ((n : Int) + 1) ∧ after n p t = 4 * ((n : Int) + 1) := by
  have h : t ≠ slot n p + 1 := by cases p <;> simp [slot] <;> omega
  unfold after
  rw [unchanged h]
  simp [before, show t ≠ 0 by omega, show t ≠ 1 by omega, show ¬ t < n by omega,
    show t ≠ n by omega]

/-- The actual reply values derived from the cumulative table. -/
theorem inventory (k : Nat) (p : Bool) :
    stock (k+3) (before (k+3) p) =
      6 :: (if p then 3 else 1) :: (List.replicate k 4 ++
         [if p then 1 else 6, if p then 6 else 3]) := by
  have mid : (List.range k).map (fun i => gain (before (k+3) p) (2+i)) =
      List.replicate k 4 := by
    have h : ∀ i ∈ List.range k, gain (before (k+3) p) (2+i) = 4 := by
      intro i hi
      replace hi := List.mem_range.mp hi
      unfold gain before
      repeat' split
      all_goals omega
    simpa only [List.map_const', List.length_range] using
      (List.map_congr_left (f := fun i => gain (before (k+3) p) (2+i))
        (g := fun _ => (4 : Int)) h)
  have part : List.range (k+3+1) =
      ([0,1] ++ (List.range k).map (fun x => 2+x)) ++ [k+2,k+3] := by
    rw [List.range_succ, List.range_succ (n := k+2)]
    have h : List.range (k+2) = [0,1] ++ (List.range k).map (fun x => 2+x) := by
      rw [Nat.add_comm k 2, List.range_add]
      rfl
    rw [h, List.append_assoc]
    rfl
  unfold stock
  rw [part, List.map_append, List.map_append, List.map_map]
  simp only [Function.comp_def, mid, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  cases p <;> simp [gain, before] <;> omega

theorem same_stock (k : Nat) :
    (stock (k+3) (before (k+3) false)).Perm (stock (k+3) (before (k+3) true)) := by
  rw [inventory, inventory]
  let m := List.replicate k (4 : Int)
  change (6 :: 1 :: (m ++ [6,3])).Perm (6 :: 3 :: (m ++ [1,6]))
  apply List.Perm.cons
  have h : (m ++ [(6 : Int),3]).Perm (3 :: (m ++ [6])) :=
    ((List.Perm.swap 3 6 []).append_left m).trans List.perm_middle
  exact ((h.cons 1).trans (List.Perm.swap 3 1 _)).trans (List.perm_middle.symm.cons 3)

theorem old_best (_hn : 3 ≤ n) (p : Bool) :
    Best (net 4 (before n p)) 1 ∧ net 4 (before n p) 1 = 2 := by
  refine ⟨?_, by rfl⟩
  intro t ht
  change net 4 (before n p) t < 2
  cases p <;> simp [net, before]
  all_goals repeat' split
  all_goals omega

theorem new_best (hn : 3 ≤ n) (p : Bool) :
    Best (net 4 (after n p)) n ∧
    net 4 (after n p) n = (if p then 3 else 1) := by
  have here : net 4 (after n p) n = (if p then 3 else 1) := by
    cases p
    · simp [net, after, swap, slot, before, show n ≠ 1 by omega, show n ≠ 0 by omega]
      omega
    · simp [net, after, swap, slot, before, gain, show n-1+1 = n by omega,
        show n-1 ≠ 0 by omega, show n-1 ≠ 1 by omega, show n-1 < n by omega,
        show n ≠ 1 by omega, show n ≠ 0 by omega]
      omega
  refine ⟨?_, here⟩
  intro t ht
  rw [here]
  cases p
  · by_cases eq : t = 1
    · subst t; simp [net, after, swap, slot, before, gain, show 2 < n by omega]
    · unfold after
      rw [unchanged_net (show t ≠ slot n false + 1 from eq)]
      simp [net, before, eq, ht]
      repeat' split
      all_goals omega
  · unfold after
    rw [unchanged_net (show t ≠ slot n true + 1 by simp [slot]; omega)]
    have h := old_best hn true
    by_cases e : t = 1
    · rw [e, h.2]; decide
    have := h.1 t e
    rw [h.2] at this
    simp
    omega

/-- No schedule with this total budget can secure a longer strictly
preferred session. Zero replies is always available. -/
theorem time_ceiling {f : Feed} {b : Nat} (zero : f 0 = 0)
    (cap : ∀ t, f t ≤ 4 * ((n : Int) + 1)) (won : Best (net 4 f) b) :
    b ≤ n := by
  by_cases e : b = 0
  · omega
  have h := won 0 (Ne.symm e)
  have := cap b
  simp [net, zero] at h
  omega

theorem hits_ceiling (hn : 3 ≤ n) (p : Bool) :
    Best (net 4 (after n p)) n ∧
    ∀ (g : Feed) (b : Nat), g 0 = 0 → (∀ t, g t ≤ 4 * ((n : Int) + 1)) →
      Best (net 4 g) b → b ≤ n :=
  ⟨(new_best hn p).1, fun _ _ h cap win => time_ceiling h cap win⟩

theorem cap_after (hn : 3 ≤ n) (p : Bool) (t : Nat) :
    after n p t ≤ 4 * ((n : Int) + 1) := by
  have h : ∀ j, t ≤ j → after n p t ≤ after n p j := by
    intro j hj
    induction hj with
    | refl => exact Int.le_refl _
    | step _ ih => exact Int.le_trans ih ((after_valid hn p).2 _)
  have high := h (n+1+t) (by omega)
  rwa [(same_total hn p _ (by omega : n < n+1+t)).2] at high

/-- The worse version offers no better payoff at ANY stopping time.
The only strict decline occurs after one reply. -/
theorem worse_everywhere (hn : 3 ≤ n) (t : Nat) :
    net 4 (after n false) t ≤ net 4 (before n false) t ∧
    (net 4 (after n false) t < net 4 (before n false) t ↔ t = 1) := by
  by_cases h : t = 1
  · subst t
    simp [net, after, swap, slot, before, gain, show 2 < n by omega]
  · unfold after
    rw [unchanged_net (show t ≠ slot n false + 1 from h)]
    omega

/-- The long visit is chosen afresh at every step, with no sunk cost. -/
theorem voluntary (hn : 3 ≤ n) (p : Bool) :
    (∀ t, t < n → 0 < plan (net 4 (after n p)) t (n-t) ∧
      Best (plan (net 4 (after n p)) t) (n-t)) ∧
    Best (plan (net 4 (after n p)) n) 0 :=
  ⟨fun _ ht => stay_by_choice (new_best hn p).1 ht, exit_by_choice (new_best hn p).1⟩

/-- The entire new visit is voluntary. Before entering, the old feed
at its chosen stop beats every stopping plan on the new feed. -/
theorem one_more_reply (hn : 3 ≤ n) :
    Valid (before n false) ∧ Valid (after n false) ∧
    Best (net 4 (before n false)) 1 ∧ Best (net 4 (after n false)) n ∧
    1 < n ∧ net 4 (before n false) 1 = 2 ∧ net 4 (after n false) n = 1 ∧
    (∀ t, net 4 (after n false) t < net 4 (before n false) 1) := by
  obtain ⟨o, x⟩ := old_best hn false
  obtain ⟨b, y⟩ := new_best hn false
  change net 4 (after n false) n = 1 at y
  refine ⟨valid hn _, after_valid hn _, o, b, by omega, x, y, ?_⟩
  intro t
  by_cases h : t = n
  · rw [h]; omega
  have := b t h
  omega

/-- A dashboard sees the two stops and even the stock of replies.
It is invariant under permutations of the stock. Both runs have the
same known price and each edit is a single adjacent exchange. -/
def Blind (r : Nat → Nat → List Int → Bool) : Prop :=
  ∀ a b xs ys, xs.Perm ys → r a b xs = r a b ys

theorem no_blind_reader (k : Nat) :
    ¬ ∃ r, Blind r ∧ (∀ p : Bool, r 1 (k+3) (stock (k+3) (before (k+3) p)) = true ↔
      net 4 (after (k+3) p) (k+3) < net 4 (before (k+3) p) 1) := by
  rintro ⟨r, blind, knows⟩
  have eq := blind 1 (k+3) _ _ (same_stock k)
  have h := knows false
  have j := knows true
  have hn : 3 ≤ k+3 := by omega
  rw [eq, (new_best hn false).2, (old_best hn false).2] at h
  rw [(new_best hn true).2, (old_best hn true).2] at j
  exact (by decide : ¬ (3 : Int) < 2) (j.mp (h.mpr (by decide)))

end OneMore.Twins
