import Std

/-!
# One More Reply · Peachédex, Gen 2
Question by Chris Pang. Lean workshop by Hearthline (ChatGPT).
Standalone edition for Lean 4.37.0-rc1. No Mathlib.
-/

/-!
# Two neighboring replies

A feed f records the total benefit from reading its first t replies.
At t = 0 the user is still outside. Reply index i is zero-based.
Swapping i and i+1 can affect only the stop after i+1 replies.
-/
namespace OneMore.Swap

abbrev Feed := Nat → Int

def gain (f : Feed) (i : Nat) : Int := f (i+1) - f i

def Valid (f : Feed) : Prop := f 0 = 0 ∧ ∀ i, f i ≤ f (i+1)

def net (c : Nat) (f : Feed) (t : Nat) : Int := f t - (c : Int) * (t : Int)

def Best (u : Feed) (a : Nat) : Prop := ∀ t, t ≠ a → u t < u a

/-- At t choose any k more replies, including zero. Subtract the past. -/
def plan (u : Feed) (t k : Nat) : Int := u (t+k) - u t

def swap (f : Feed) (i t : Nat) : Int :=
  if t = i+1 then f i + gain f (i+1) else f t

variable {f u v : Feed} {a b c i t : Nat}

theorem still_best (h : Best u a) (ht : t ≤ a) : Best (plan u t) (a-t) := by
  intro j hj
  have s := h (t+j) (by omega)
  unfold plan
  rw [show t + (a - t) = a by omega]
  omega

theorem stay_by_choice (h : Best u a) (ht : t < a) :
    0 < plan u t (a-t) ∧ Best (plan u t) (a-t) := by
  have s := still_best h (Nat.le_of_lt ht)
  have z := s 0 (by omega)
  exact ⟨by simpa [plan] using z, s⟩

theorem exit_by_choice (h : Best u a) : Best (plan u a) 0 := by
  simpa using still_best h (Nat.le_refl a)

/-- Any strict loss requires worsening the old stopping option. -/
theorem lost_option (h : Best v b) (loss : v b < u a) : v a < u a := by
  by_cases eq : a = b
  · subst b; exact loss
  · exact Int.lt_trans (h a eq) loss

theorem unchanged (h : t ≠ i+1) : swap f i t = f t := ite_eq_right h

theorem unchanged_net (h : t ≠ i+1) : net c (swap f i) t = net c f t := by
  rw [net, unchanged h, net]

theorem moved_down (f : Feed) (i : Nat) :
    gain (swap f i) (i+1) = gain f i := by
  simp [gain, swap]
  omega

theorem moved_up (f : Feed) (i : Nat) :
    gain (swap f i) i = gain f (i+1) := by
  simp [gain, swap]
  omega

theorem same_replies (hi : t ≠ i) (hj : t ≠ i+1) :
    gain (swap f i) t = gain f t := by
  unfold gain
  rw [unchanged hj, unchanged (show t+1 ≠ i+1 by omega)]

theorem valid_swap (h : Valid f) (i : Nat) : Valid (swap f i) := by
  refine ⟨by simp [swap, h.1], ?_⟩
  intro t
  suffices 0 ≤ gain (swap f i) t by unfold gain at this; omega
  have good : ∀ j, 0 ≤ gain f j := by
    intro j
    have := h.2 j
    unfold gain
    omega
  by_cases ht : t = i
  · rw [ht, moved_up]; apply good
  by_cases hu : t = i+1
  · rw [hu, moved_down]; apply good
  rw [same_replies ht hu]
  apply good

theorem adjustment (c : Nat) (f : Feed) (i : Nat) :
    net c (swap f i) (i+1) = net c f (i+1) - (gain f i - gain f (i+1)) := by
  simp [net, swap, gain]
  omega

/-- With different strict stops, one of them must separate the two replies.
Which one it is decides who gained, even without the values. -/
theorem direction (old : Best (net c f) a) (new : Best (net c (swap f i)) b)
    (diff : a ≠ b) :
    (a = i+1 ∧ net c (swap f i) b < net c f a) ∨
    (b = i+1 ∧ net c f a < net c (swap f i) b) := by
  by_cases atOld : a = i+1
  · left
    refine ⟨atOld, ?_⟩
    rw [unchanged_net (show b ≠ i+1 by omega)]
    exact old b diff.symm
  · have h := new a diff
    rw [unchanged_net atOld] at h
    refine Or.inr ⟨?_, h⟩
    by_cases hb : b = i+1
    · exact hb
    rw [unchanged_net hb] at h
    exact False.elim ((Int.lt_irrefl _) (Int.lt_trans h (old b diff.symm)))

theorem loss_iff (old : Best (net c f) a) (new : Best (net c (swap f i)) b)
    (diff : a ≠ b) :
    net c (swap f i) b < net c f a ↔ a = i+1 := by
  rcases direction old new diff with h | h <;> omega

theorem improvement_iff (old : Best (net c f) a) (new : Best (net c (swap f i)) b)
    (diff : a ≠ b) :
    net c f a < net c (swap f i) b ↔ b = i+1 := by
  rcases direction old new diff with h | h <;> omega

def RunnerUp (u : Feed) (a b : Nat) : Prop :=
  b ≠ a ∧ ∀ t, t ≠ a → t ≠ b → u t < u b

/-- The loss at the old stop must exceed the lead over the runner-up.
At equality, strict choice is lost. -/
theorem switch_iff (c : Nat) (f : Feed) (i b : Nat) :
    (b ≠ i+1 ∧ Best (net c (swap f i)) b) ↔
    (RunnerUp (net c f) (i+1) b ∧
     net c f (i+1) - net c f b < gain f i - gain f (i+1)) := by
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨⟨hb, ?_⟩, ?_⟩
    · intro j hj hne
      have k := h j hne
      rwa [unchanged_net hj, unchanged_net hb] at k
    · have k := h (i+1) hb.symm
      rw [adjustment, unchanged_net hb] at k
      omega
  · rintro ⟨⟨hb, best⟩, h⟩
    refine ⟨hb, ?_⟩
    intro j hj
    rw [unchanged_net hb]
    by_cases eq : j = i+1
    · rw [eq, adjustment]; omega
    rw [unchanged_net eq]
    exact best j eq hj

end OneMore.Swap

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

namespace OneMore.Door

/-! The answer is worth V and arrives on turn d. At elapsed time t the
user chooses how many more turns k to spend. Each costs one. Choosing
zero means staying out at the start or leaving immediately thereafter. -/

/-- Keep an answer already received. Charge only for future turns. -/
def payoff (V d t k : Nat) : Int :=
  (if d ≤ t + k then (V : Int) else 0) - k

/-- Every other stopping time, including an earlier departure, loses strictly. -/
def StrictBest (V d t k : Nat) : Prop :=
  ∀ j, j ≠ k → payoff V d t j < payoff V d t k

variable {V d t f : Nat}

/-- Before delivery, finishing is uniquely best exactly when the answer
is worth more than the remaining wait. Equality gives a tie with leaving. -/
theorem finish_iff (before : t < d) :
    StrictBest V d t (d - t) ↔ d - t < V := by
  have reaches : d ≤ t + (d - t) := by omega
  constructor
  · intro best
    have h := best 0 (by omega)
    unfold payoff at h
    rw [ite_eq_right (by omega), ite_eq_left reaches] at h
    omega
  · intro worth j other
    unfold payoff
    rw [ite_eq_left reaches]
    split <;> omega

/-- With a worthwhile answer, each fresh decision before delivery spends
a positive number of turns and stops exactly at delivery. -/
theorem continue_to_delivery (worth : d < V) (before : t < d) :
    0 < d - t ∧ StrictBest V d t (d - t) :=
  ⟨by omega, (finish_iff before).mpr (by omega)⟩

theorem voluntary_entry (delay : 0 < d) (worth : d < V) :
    payoff V d 0 0 = 0 ∧ StrictBest V d 0 d := by
  exact ⟨by simp [payoff, Nat.ne_of_gt delay], (continue_to_delivery worth delay).2⟩

theorem exit_on_delivery (V d : Nat) : StrictBest V d d 0 := by
  intro j other
  simp [payoff]
  omega

/-- Offer the very same answer sooner. Completing the fast route now
beats *every* plan on the slow route, even its voluntary optimum. -/
theorem faster_route_wins (delay : 0 < f) (faster : f < d) (worth : d < V) :
    StrictBest V d 0 d ∧ StrictBest V f 0 f ∧
      ∀ k, payoff V d 0 k < payoff V f 0 f := by
  refine ⟨(voluntary_entry (by omega) worth).2, (voluntary_entry delay (by omega)).2, ?_⟩
  intro k
  simp [payoff]
  split <;> omega

end OneMore.Door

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
