import Std

/-!
# The Cost of Remembering
Christopher D. Pang with Hearthline · A question after The Price of Honesty

Fix one episode, with no resets or new grounds. Each input names a disclosure
for which a charge is offered. "First" here means first *eligible* offer
in this stream. The model makes no judgment about whether any charge is due.

The earlier one_bit_iff labels existing graph states. This file asks what
an online listener must actually distinguish. The controller sees only its
current state and the next ID. All finite histories and continuations are
allowed. A separate result treats an externally supplied view of history.
-/

namespace TheCostOfRemembering

structure Listener (ID State : Type) where
  start : State
  next : State → ID → State
  charge : State → ID → Bool

variable {I S : Type} {n m b : Nat}

def after (L : Listener I S) (h : List I) : S := h.foldl L.next L.start

def says (L : Listener I S) (h : List I) (i : I) := L.charge (after L h) i

/-- Even with intervening events, a charged ID cannot be charged again. -/
def AtMostOnce (L : Listener I S) : Prop :=
  ∀ h i rest, says L h i = true → says L (h ++ [i] ++ rest) i = false

/-- The stronger contract requires the first offer and suppresses repeats. -/
def FirstOnly (L : Listener I S) : Prop :=
  ∀ h i, says L h i = true ↔ i ∉ h

theorem FirstOnly.safe {L : Listener I S} (good : FirstOnly L) : AtMostOnce L := by
  intro h i rest _
  apply Bool.eq_false_iff.mpr
  intro again
  exact (good _ _).mp again (by simp)

/-- One possible memory state costs zero bits. -/
def quiet (I : Type) : Listener I Unit := ⟨(), fun _ _ => (), fun _ _ => false⟩

theorem silence_suffices : AtMostOnce (quiet I) := fun _ _ _ _ => rfl

/-- No obligation to charge first is needed for this lower bound.
If one charge ever occurs, its before and after states are distinguishable. -/
theorem a_charge_changes_state {L : Listener I S} (safe : AtMostOnce L)
    {h : List I} {i : I} (paid : says L h i = true) :
    after L h ≠ after L (h ++ [i]) := by
  have no := safe h i [] paid
  rw [List.append_nil] at no
  unfold says at paid no
  intro same
  rw [same, no] at paid
  contradiction

theorem one_state_iff_silent {L : Listener I S} [Subsingleton S] :
    AtMostOnce L ↔ ∀ h i, says L h i = false := by
  constructor
  · intro safe h i
    apply Bool.eq_false_iff.mpr
    exact fun paid => a_charge_changes_state safe paid (Subsingleton.elim _ _)
  · exact fun never h i rest _ => never _ _

/-! ## What information must be distinguishable?

The next answer for ID i recovers whether i is in the history. Two
histories may share a state only if they agree on every membership query.
-/

theorem same_state_same_seen {L : Listener I S} (good : FirstOnly L)
    {h k : List I} (same : after L h = after L k) (i : I) : i ∈ h ↔ i ∈ k := by
  have neg : i ∉ h ↔ i ∉ k := by
    rw [← good, ← good]
    unfold says
    rw [same]
  exact ⟨fun hi => Classical.byContradiction fun hk => neg.mpr hk hi,
         fun hk => Classical.byContradiction fun hi => neg.mp hi hk⟩

/-- Equal counts do not identify the ID that already paid. -/
theorem count_alone_fails {L : Listener I S} (good : FirstOnly L)
    {i j : I} (ne : i ≠ j) : after L [i] ≠ after L [j] := by
  intro same
  have := (same_state_same_seen good same i).mp (by simp)
  exact ne (List.mem_singleton.mp this)

/-- With a view supplied anew at every turn, this is the exact condition
for zero additional private state. Computing the view may cost storage. -/
theorem no_private_memory_iff {V : Type} (view : List I → V) :
    (∃ answer : V → I → Bool, ∀ h i, answer (view h) i = true ↔ i ∉ h) ↔
      ∀ h k, view h = view k → ∀ i, (i ∈ h ↔ i ∈ k) := by
  classical
  constructor
  · rintro ⟨answer, good⟩ h k eq i
    have neg : i ∉ h ↔ i ∉ k := by rw [← good, ← good, eq]
    exact ⟨fun hi => Classical.byContradiction fun hk => neg.mpr hk hi,
           fun hk => Classical.byContradiction fun hi => neg.mp hi hk⟩
  · intro separates
    refine ⟨fun v i => decide (∃ h, view h = v ∧ i ∉ h), ?_⟩
    intro h i
    rw [decide_eq_true_eq]
    exact ⟨fun ⟨k, e, no⟩ hi => no ((separates h k e.symm i).mp hi),
      fun hi => ⟨h, rfl, hi⟩⟩

/-! ## Necessity for any number of independent IDs -/

/-- Every n-bit pattern is realized by an actual input history. -/
def history (u : Fin (2^n)) : List (Fin n) :=
  (List.ofFn (fun i : Fin n => i)).filter (fun i => u.val.testBit i.val)

theorem recorded (u : Fin (2^n)) (i : Fin n) :
    i ∈ history u ↔ u.val.testBit i.val = true := by
  simp [history, List.mem_ofFn]

theorem distinct_histories {L : Listener (Fin n) S} (good : FirstOnly L) :
    Function.Injective (fun u : Fin (2^n) => after L (history u)) := by
  intro u v same
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases less : i < n
  · apply Bool.eq_iff_iff.mpr
    exact (recorded u ⟨i, less⟩).symm.trans
      ((same_state_same_seen good same ⟨i, less⟩).trans (recorded v ⟨i, less⟩))
  · have le : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.isLt le),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt le)]

/- The finite pigeonhole argument from Lean PEACHES, Closing Time. -/
private def squeeze (gap y : Fin (m+1)) (hy : y ≠ gap) : Fin m :=
  ⟨if y.val < gap.val then y.val else y.val - 1, by
    have ne : y.val ≠ gap.val := fun e => hy (Fin.ext e)
    split <;> omega⟩

private theorem squeeze_cancel (gap x y : Fin (m+1)) (hx : x ≠ gap) (hy : y ≠ gap)
    (he : squeeze gap x hx = squeeze gap y hy) : x = y := by
  have nx : x.val ≠ gap.val := fun e => hx (Fin.ext e)
  have ny : y.val ≠ gap.val := fun e => hy (Fin.ext e)
  have e := congrArg Fin.val he
  simp only [squeeze, Fin.val_mk] at e
  apply Fin.ext
  split at e <;> split at e <;> omega

private theorem fin_bound {n : Nat} (f : Fin n → Fin m) (inj : Function.Injective f) :
    n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      have ne (i : Fin n) : f i.succ ≠ f 0 := fun he => Fin.succ_ne_zero i (inj he)
      let g := fun i : Fin n => squeeze (f 0) (f i.succ) (ne i)
      apply Nat.succ_le_succ
      apply ih g
      intro i j e
      exact Fin.succ_inj.mp (inj (squeeze_cancel (f 0) _ _ (ne i) (ne j) e))

/-! ## Sufficiency using the actual bits of a natural number -/

def remember (room : 2^n ≤ m) : Listener (Fin n) (Fin m) where
  start := ⟨0, Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) room⟩
  next u i := ⟨(u.val ||| 2^i.val) % 2^n,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) room⟩
  charge u i := !(u.val.testBit i.val)

theorem remembered (room : 2^n ≤ m) (h : List (Fin n)) (u : Fin m) (i : Fin n) :
    (h.foldl (remember room).next u).val.testBit i.val = true ↔
      u.val.testBit i.val = true ∨ i ∈ h := by
  induction h generalizing u with
  | nil => simp
  | cons a h ih =>
    rw [List.foldl_cons, ih]
    simp only [remember, Nat.testBit_mod_two_pow, decide_eq_true i.isLt,
      Bool.true_and, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_cons, Fin.ext_iff]
    rw [or_assoc, (show a.val = i.val ↔ i.val = a.val from eq_comm)]

theorem remember_works (room : 2^n ≤ m) : FirstOnly (remember room) := by
  intro h i
  have seen := remembered room h (remember room).start i
  have init : (remember room).start.val.testBit i.val = false :=
    Nat.testBit_lt_two_pow (Nat.pow_pos (by decide))
  rw [init] at seen
  change (!((h.foldl (remember room).next (remember room).start).val.testBit i.val)) = true ↔ _
  rw [Bool.not_eq_true']
  simpa using (not_congr seen).trans (by simp)


theorem states_iff :
    (∃ L : Listener (Fin n) (Fin m), FirstOnly L) ↔ 2^n ≤ m := by
  constructor
  · rintro ⟨L, good⟩
    exact fin_bound _ (distinct_histories good)
  · exact fun room => ⟨remember room, remember_works room⟩

theorem bits_iff :
    (∃ L : Listener (Fin n) (Fin (2^b)), FirstOnly L) ↔ n ≤ b := by
  rw [states_iff]
  constructor
  · intro room
    exact Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge room
      (Nat.pow_lt_pow_right (by decide) lt)
  · exact Nat.pow_le_pow_right (by decide)

theorem one_disclosure :
    (∃ L : Listener (Fin 1) (Fin m), FirstOnly L) ↔ 2 ≤ m :=
  states_iff (n := 1)

/-! ## The middle case

Require at least one charge somewhere, while keeping the at-most-once
rule. A listener may spend one shared allowance and decline everything
after that. Even with many IDs this weaker contract costs exactly one bit.
-/

def MayCharge (L : Listener I S) := ∃ h i, says L h i = true

def singleUse (I : Type) (room : 2 ≤ m) : Listener I (Fin m) where
  start := ⟨0, by omega⟩
  next _ _ := ⟨1, by omega⟩
  charge q _ := decide (q.val = 0)

theorem singleUse_safe (room : 2 ≤ m) : AtMostOnce (singleUse I room) := by
  intro h i rest _
  have spent (xs : List I) :
      (xs.foldl (singleUse I room).next ⟨1, by omega⟩).val = 1 := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  have value : (after (singleUse I room) (h ++ [i] ++ rest)).val = 1 := by
    unfold after
    rw [List.foldl_append, List.foldl_append]
    exact spent rest
  change decide ((after (singleUse I room) (h ++ [i] ++ rest)).val = 0) = false
  rw [value]
  decide

theorem nontrivial_iff (i : I) :
    (∃ L : Listener I (Fin m), AtMostOnce L ∧ MayCharge L) ↔ 2 ≤ m := by
  constructor
  · rintro ⟨L, safe, h, j, paid⟩
    have ne := a_charge_changes_state safe paid
    have diff : (after L h).val ≠ (after L (h ++ [j])).val :=
      fun e => ne (Fin.ext e)
    omega
  · intro room
    refine ⟨singleUse I room, singleUse_safe room, [], i, ?_⟩
    rfl

end TheCostOfRemembering
