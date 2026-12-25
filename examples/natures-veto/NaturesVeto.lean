import Std

/-!
# Nature's Veto · A deadline without a referee
Christopher D. Pang with Hearthline

An officer has a faithful snapshot of one named seat per authority.
A timely accurate answer states the common truth bit. At most k seats can
lie or refuse, together. Up to s additional accurate votes can be late.
Below, "refused" denotes a missing seat charged to the fault budget.
An authority's motive is never observed or required.

The officer sees only yes, no, or missing. A better informed observer
can also distinguish every refusal from every late answer. We compare
these observers on actual records and on worst-case guarantees.

Standalone Lean 4 with Std. The lists preserve the order of identities.
-/

namespace Deadline

inductive Mark where
  | vote (value : Bool)
  | refused
  | late
  deriving Repr, DecidableEq

open Mark

abbrev History := List Mark
abbrev Board := List (Option Bool)

def erase : History → Board
  | [] => []
  | vote b :: t => some b :: erase t
  | refused :: t => none :: erase t
  | late :: t => none :: erase t

def votes (b : Bool) (v : Board) := v.count (some b)
def missing (v : Board) := v.count none

/-- To explain b, only the observed votes against it and the actual refusals
    must be charged to k. A faulty voter who happens to agree costs nothing
    in this minimum explanation. -/
def Valid (b : Bool) (k s : Nat) (h : History) : Prop :=
  h.count (vote (!b)) + h.count refused ≤ k ∧ h.count late ≤ s

def Fits (b : Bool) (k s : Nat) (v : Board) : Prop :=
  ∃ h, erase h = v ∧ Valid b k s h

def Feasible (k s : Nat) (v : Board) : Prop := ∃ b, Fits b k s v

def Ambiguous (k s : Nat) (v : Board) : Prop := Fits true k s v ∧ Fits false k s v

/-- A definite verdict requires a possible history. Contradictory evidence
    does not certify either answer. -/
def Forced (b : Bool) (k s : Nat) (v : Board) : Prop :=
  Fits b k s v ∧ ¬ Fits (!b) k s v

theorem tally (v : Board) : votes true v + votes false v + missing v = v.length := by
  unfold votes missing
  induction v with
  | nil => rfl
  | cons x v ih => rcases x with _ | (_ | _) <;> simp <;> omega

theorem erase_votes (h : History) (b : Bool) :
    votes b (erase h) = h.count (vote b) := by
  unfold votes
  induction h with
  | nil => rfl
  | cons x t ih => rcases x with (_ | _) | _ | _ <;> cases b <;> simp [erase, ih]

theorem erase_missing (h : History) :
    missing (erase h) = h.count refused + h.count late := by
  unfold missing
  induction h with
  | nil => rfl
  | cons x t ih => cases x <;> simp [erase] <;> omega

/-- A hypothetical completion, in seat order. Mark the first r missing
    names as refusals. No claim is made about what they actually did. -/
def fill : Nat → Board → History
  | _, [] => []
  | r, some b :: t => vote b :: fill r t
  | 0, none :: t => late :: fill 0 t
  | r+1, none :: t => refused :: fill r t

@[simp] theorem erase_fill (r : Nat) (v : Board) : erase (fill r v) = v := by
  induction v generalizing r with
  | nil => rfl
  | cons x v ih => cases x <;> cases r <;> simp [fill, erase, ih]

theorem fill_refusals (r : Nat) (v : Board) (hr : r ≤ missing v) :
    (fill r v).count refused = r := by
  induction v generalizing r with
  | nil => simp [missing] at hr; simp [fill, hr]
  | cons x v ih =>
    cases x with
    | some b => simp [fill, ih r (by simpa [missing] using hr)]
    | none =>
      cases r with
      | zero => simp [fill, ih 0 (Nat.zero_le _)]
      | succ r => simp [fill, ih r (by simpa [missing] using hr)]

theorem valid_counts (b : Bool) (k s : Nat) (h : History) :
    Valid b k s h ↔ votes (!b) (erase h) + h.count refused ≤ k ∧
      missing (erase h) ≤ s + h.count refused := by
  rw [Valid, erase_votes, erase_missing]
  omega

/-- The entire interval of possible refusal counts, including endpoints. -/
theorem count_iff (b : Bool) (k s r : Nat) (v : Board) :
    (∃ h, erase h = v ∧ Valid b k s h ∧ h.count refused = r) ↔
      missing v - s ≤ r ∧ r ≤ missing v ∧ votes (!b) v + r ≤ k := by
  constructor
  · rintro ⟨h, rfl, ok, rfl⟩
    rw [valid_counts] at ok
    have eq := erase_missing h
    omega
  · rintro ⟨lo, hi, bound⟩
    refine ⟨fill r v, erase_fill .., ?_, fill_refusals r v hi⟩
    rw [valid_counts, erase_fill, fill_refusals r v hi]
    omega

/-- Natural subtraction truncates at zero. This charges only those
    absences which could not all have been honest delays. -/
theorem fits_iff (b : Bool) (k s : Nat) (v : Board) :
    Fits b k s v ↔ votes (!b) v + (missing v - s) ≤ k := by
  constructor
  · rintro ⟨h, rfl, ok⟩
    rw [valid_counts] at ok
    omega
  · intro q
    obtain ⟨h, eq, ok, _⟩ := (count_iff b k s (missing v - s) v).mpr (by omega)
    exact ⟨h, eq, ok⟩

theorem forced_iff (b : Bool) (k s : Nat) (v : Board) :
    Forced b k s v ↔ votes (!b) v + (missing v - s) ≤ k ∧
      k < votes b v + (missing v - s) := by
  rw [Forced, fits_iff, fits_iff, Bool.not_not]
  omega

theorem ambiguous_iff (k s : Nat) (v : Board) :
    Ambiguous k s v ↔ max (votes true v) (votes false v) + (missing v - s) ≤ k := by
  simp only [Ambiguous, fits_iff, Bool.not_true, Bool.not_false]
  omega

/-! ## A single completion that works in both worlds -/

/-- Label as many absences late as permitted. The resulting history is
    computed from public information alone, before a truth is proposed. -/
def generous (s : Nat) (v : Board) := fill (missing v - s) v

theorem generous_iff (b : Bool) (k s : Nat) (v : Board) :
    Valid b k s (generous s v) ↔ Fits b k s v := by
  rw [valid_counts, generous, erase_fill, fill_refusals _ _ (Nat.sub_le ..), fits_iff]
  omega

theorem shared_history_iff (k s : Nat) (v : Board) :
    Ambiguous k s v ↔ ∃ h, erase h = v ∧ Valid true k s h ∧ Valid false k s h := by
  constructor
  · rintro ⟨hy, hn⟩
    exact ⟨generous s v, erase_fill .., (generous_iff ..).mpr hy, (generous_iff ..).mpr hn⟩
  · rintro ⟨h, eq, hy, hn⟩
    exact ⟨⟨h, eq, hy⟩, ⟨h, eq, hn⟩⟩

/-- A scope is any restriction stated in terms of visible records.
    The full observer sees the actual refusal and delay labels. -/
def Informed (scope : Board → Prop) (k s : Nat) (f : History → Bool) : Prop :=
  ∀ h, scope (erase h) → ∀ b, Valid b k s h → f h = b

def Correct (scope : Board → Prop) (k s : Nat) (f : Board → Bool) : Prop :=
  ∀ v, scope v → ∀ b, Fits b k s v → f v = b

/-- Any full-information rule guaranteed on a visible scope can be run
    on the generous hypothetical history to obtain a label-free rule. -/
theorem remove_referee {scope : Board → Prop} {k s : Nat} {f : History → Bool}
    (ok : Informed scope k s f) : Correct scope k s (fun v => f (generous s v)) := by
  intro v hv b hb
  exact ok (generous s v) (by simpa only [generous, erase_fill] using hv)
    b ((generous_iff ..).mpr hb)

theorem labels_cost_zero (scope : Board → Prop) (k s : Nat) :
    (∃ f, Informed scope k s f) ↔ ∃ g, Correct scope k s g := by
  constructor
  · rintro ⟨_, ok⟩
    exact ⟨_, remove_referee ok⟩
  · rintro ⟨g, ok⟩
    exact ⟨fun h => g (erase h), fun h hh b hb => ok _ hh b ⟨h, rfl, hb⟩⟩

/-- Release only if safe is possible and unsafe is excluded. On an
    impossible board the Boolean output is false by convention. -/
def cautious (k s : Nat) (v : Board) : Bool :=
  decide (votes false v + (missing v - s) ≤ k ∧ k < votes true v + (missing v - s))

theorem cautious_iff (k s : Nat) (v : Board) :
    cautious k s v = true ↔ Forced true k s v := by
  rw [cautious, decide_eq_true_eq, forced_iff]
  rfl

/-- Any rule that never releases an unsafe model releases only where
    this rule also releases, on records that can actually occur. -/
theorem cautious_maximal (k s : Nat) (f : Board → Bool)
    (sound : ∀ v, Fits false k s v → f v = false) (v : Board)
    (hv : Feasible k s v) (yes : f v = true) : cautious k s v = true := by
  have hu : ¬ Fits false k s v := fun h => Bool.noConfusion (yes.symm.trans (sound v h))
  apply (cautious_iff ..).mpr
  obtain ⟨b, hb⟩ := hv
  cases b
  · exact (hu hb).elim
  · exact ⟨hb, hu⟩

theorem possible_rule_iff (scope : Board → Prop) (k s : Nat) :
    (∃ g, Correct scope k s g) ↔ ∀ v, scope v → ¬ Ambiguous k s v := by
  constructor
  · rintro ⟨g, ok⟩ v hv ⟨hy, hn⟩
    exact Bool.noConfusion ((ok v hv true hy).symm.trans (ok v hv false hn))
  · intro noTie
    refine ⟨cautious k s, ?_⟩
    intro v hv b hb
    cases b
    · apply Bool.eq_false_iff.mpr
      intro h
      exact ((cautious_iff ..).mp h).2 hb
    · exact (cautious_iff ..).mpr ⟨hb, fun hn => noTie v hv ⟨hb, hn⟩⟩

/-- The same strict majority rule works on every solvable scope and
    needs no budget parameters. Only timely votes enter this count. -/
def majority (v : Board) : Bool := decide (votes false v < votes true v)

theorem majority_iff (scope : Board → Prop) (k s : Nat) :
    Correct scope k s majority ↔ ∃ g, Correct scope k s g := by
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  intro works v hv b hb
  have nt := (possible_rule_iff ..).mp works v hv
  rw [ambiguous_iff] at nt
  rw [fits_iff] at hb
  cases b <;> simp only [Bool.not_true, Bool.not_false, majority,
    decide_eq_true_eq, decide_eq_false_iff_not] at * <;> omega

/-! ## Exactly w absences, then every possible number -/

def seats (n : Nat) (v : Board) := v.length = n
def slice (n w : Nat) (v : Board) := v.length = n ∧ missing v = w

def panel (y z w : Nat) : Board :=
  List.replicate y (some true) ++ List.replicate z (some false) ++ List.replicate w none

theorem panel_tallies (y z w : Nat) :
    votes true (panel y z w) = y ∧ votes false (panel y z w) = z ∧
    missing (panel y z w) = w ∧ (panel y z w).length = y + z + w := by
  simp [panel, votes, missing, List.count_replicate, Nat.add_assoc]

/-- An empty class is never evidence that a policy succeeded. -/
theorem slice_nonempty_iff (n k s w : Nat) :
    (∃ v, slice n w v ∧ Feasible k s v) ↔ w ≤ n ∧ w ≤ k + s := by
  constructor
  · rintro ⟨v, ⟨len, count⟩, b, hv⟩
    have t := tally v
    rw [fits_iff] at hv
    omega
  · intro h
    obtain ⟨_, z, hw, hn⟩ := panel_tallies (n-w) 0 w
    refine ⟨panel (n-w) 0 w, ⟨by omega, hw⟩, true, ?_⟩
    rw [fits_iff, Bool.not_true]
    omega

/-- At the boundary, split the timely replies as evenly as possible. -/
theorem slice_collision_iff (n k s w : Nat) :
    (∃ v, slice n w v ∧ Ambiguous k s v) ↔
      w ≤ n ∧ n - w + 2 * (w - s) ≤ 2*k := by
  constructor
  · rintro ⟨v, ⟨len, count⟩, hv⟩
    have t := tally v
    rw [ambiguous_iff] at hv
    omega
  · intro h
    let y := (n-w)/2
    let z := n-w-y
    obtain ⟨hy, hz, hw, hn⟩ := panel_tallies y z w
    refine ⟨panel y z w, ⟨by omega, hw⟩, ?_⟩
    rw [ambiguous_iff, hy, hz, hw]
    omega

theorem fixed_missing_iff (n k s w : Nat) (hw : w ≤ n) :
    (∃ g, Correct (slice n w) k s g) ↔ 2*k < n - w + 2 * (w - s) := by
  rw [possible_rule_iff]
  constructor
  · intro good
    apply Nat.lt_of_not_ge
    intro bad
    obtain ⟨v, hv, amb⟩ := (slice_collision_iff ..).mpr ⟨hw, bad⟩
    exact good v hv amb
  · intro gap v hv amb
    have eq := (slice_collision_iff ..).mp ⟨v, hv, amb⟩
    omega

/-- For fixed n,k,s the guarantee is weakest at w = s when s ≤ n.
    Each step away from s in either direction improves the margin by one. -/
theorem distance_iff (n k s w : Nat) (hw : w ≤ n) :
    (∃ g, Correct (slice n w) k s g) ↔ 2*k+s < n + ((w-s) + (s-w)) := by
  rw [fixed_missing_iff n k s w hw]
  omega

/-- Every possible number of absences. The lower bound only needs the
    one class with min(n,s) absences. -/
theorem deadline_iff (n k s : Nat) :
    (∃ g, Correct (seats n) k s g) ↔ 2*k + s < n := by
  constructor
  · rintro ⟨g, ok⟩
    have bound := (fixed_missing_iff n k s (min n s) (Nat.min_le_left ..)).mp
      ⟨g, fun v hv => ok v hv.1⟩
    omega
  · intro gap
    rw [possible_rule_iff]
    intro v hv amb
    have eq := (slice_collision_iff n k s (missing v)).mp ⟨v, ⟨hv, rfl⟩, amb⟩
    omega

/-- At the universal bound a simple yes threshold attains the guarantee. -/
def enoughYes (k : Nat) (v : Board) := decide (k < votes true v)

theorem enough_yes_iff (n k s : Nat) :
    Correct (seats n) k s (enoughYes k) ↔ 2*k + s < n := by
  refine ⟨fun ok => (deadline_iff ..).mp ⟨_, ok⟩, ?_⟩
  intro gap v len b hb
  have sum := tally v
  unfold seats at len
  rw [fits_iff] at hb
  cases b <;> simp only [Bool.not_false, Bool.not_true, enoughYes,
    decide_eq_true_eq, decide_eq_false_iff_not] at * <;> omega

/-- Even an infallible referee cannot lower the worst-case threshold. -/
theorem referee_iff (n k s : Nat) :
    (∃ f, Informed (seats n) k s f) ↔ 2*k + s < n := by
  rw [labels_cost_zero, deadline_iff]

/-- A single board shows why a clock without a delivery bound is insufficient. -/
theorem all_late (n k s : Nat) (hs : n ≤ s) :
    ∀ b, Valid b k s (List.replicate n late) := by
  intro b
  simp [Valid, List.count_replicate, hs]

theorem no_delay_bound (n k : Nat) :
    ¬ ∃ g, ∀ s, Correct (seats n) k s g := by
  rintro ⟨g, ok⟩
  have bad := (deadline_iff n k n).mp ⟨g, ok n⟩
  omega

/-! ## When do the actual labels help on one record? -/

/-- Could some truthful report of the missing labels resolve a tie?
    To matter, the extra refusals must rule out the minority's world
    while leaving the majority's world possible. -/
def CanResolve (k s : Nat) (v : Board) : Prop :=
  ∃ h b, erase h = v ∧ Valid b k s h ∧ ¬ Valid (!b) k s h

theorem resolve_iff (k s : Nat) (v : Board) (amb : Ambiguous k s v) :
    CanResolve k s v ↔ votes true v ≠ votes false v ∧
      k < max (votes true v) (votes false v) + missing v := by
  rw [ambiguous_iff] at amb
  constructor
  · rintro ⟨h, b, rfl, one, other⟩
    rw [valid_counts] at one other
    have hw := erase_missing h
    cases b <;> simp only [Bool.not_true, Bool.not_false] at * <;> omega
  · intro q
    let r := k - max (votes true v) (votes false v) + 1
    by_cases p : votes false v < votes true v
    · obtain ⟨h, eq, ok, hr⟩ := (count_iff true k s r v).mpr (by rw [Bool.not_true]; omega)
      refine ⟨h, true, eq, ok, ?_⟩
      rw [valid_counts, eq, hr, Bool.not_not]
      omega
    · obtain ⟨h, eq, ok, hr⟩ := (count_iff false k s r v).mpr (by rw [Bool.not_false]; omega)
      refine ⟨h, false, eq, ok, ?_⟩
      rw [valid_counts, eq, hr, Bool.not_not]
      omega

/-- On feasible histories one trusted bit about the refusal count suffices
    to recover everything the full labels tell us about the truth. -/
def decisive (k : Nat) (h : History) : Bool :=
  decide (k < max (votes true (erase h)) (votes false (erase h)) + h.count refused)

theorem one_bit_iff (k s : Nat) (h : History) (ok : ∃ b, Valid b k s h) (b : Bool) :
    Valid b k s h ↔ decisive k h = false ∨ majority (erase h) = b := by
  obtain ⟨c, hc⟩ := ok
  rw [valid_counts] at hc ⊢
  cases b <;> cases c <;>
    simp only [decisive, majority, Bool.not_true, Bool.not_false, decide_eq_true_eq,
      decide_eq_false_iff_not] at * <;> omega

/-! ## Can an individual blank be identified?

Write the record as left ++ [none] ++ right. The marked location is a
particular named seat. The rest of the record is kept fixed throughout.
-/

def CanBe (b : Bool) (k s : Nat) (left right : Board) (m : Mark) : Prop :=
  ∃ l r : History, erase l = left ∧ erase r = right ∧ Valid b k s (l ++ m :: r)

theorem split_history (h : History) (left right : Board)
    (e : erase h = left ++ right) :
    ∃ l r : History, erase l = left ∧ erase r = right ∧ h = l ++ r := by
  induction left generalizing h with
  | nil => exact ⟨[], h, rfl, e, rfl⟩
  | cons a left ih =>
    cases h with
    | nil => simp [erase] at e
    | cons m t =>
      have tail : erase t = left ++ right := by
        cases m <;> simp [erase] at e <;> exact e.2
      obtain ⟨l, r, el, er, eq⟩ := ih t tail
      refine ⟨m :: l, r, ?_, er, by rw [eq]; rfl⟩
      cases m <;> simp [erase, el] at e ⊢ <;> exact e.1

theorem erase_append (l r : History) : erase (l ++ r) = erase l ++ erase r := by
  induction l with
  | nil => rfl
  | cons m l ih => cases m <;> simp [erase, ih]

theorem seat_late_iff (b : Bool) (k s : Nat) (left right : Board) :
    CanBe b k s left right late ↔ 0 < s ∧ Fits b k (s-1) (left ++ right) := by
  constructor
  · rintro ⟨l, r, rfl, rfl, hv⟩
    simp [Valid] at hv
    exact ⟨by omega, l ++ r, erase_append .., by simp [Valid]; omega⟩
  · rintro ⟨hs, h, e, hv⟩
    obtain ⟨l, r, el, er, rfl⟩ := split_history h left right e
    refine ⟨l, r, el, er, ?_⟩
    simp [Valid] at hv ⊢
    omega

theorem seat_refused_iff (b : Bool) (k s : Nat) (left right : Board) :
    CanBe b k s left right refused ↔ 0 < k ∧ Fits b (k-1) s (left ++ right) := by
  constructor
  · rintro ⟨l, r, rfl, rfl, hv⟩
    simp [Valid] at hv
    exact ⟨by omega, l ++ r, erase_append .., by simp [Valid]; omega⟩
  · rintro ⟨hk, h, e, hv⟩
    obtain ⟨l, r, el, er, rfl⟩ := split_history h left right e
    refine ⟨l, r, el, er, ?_⟩
    simp [Valid] at hv ⊢
    omega

/-- On a feasible hypothesis the criterion is independent of which
    particular missing seat we point at. Each could have either cause. -/
theorem unresolved_seat_iff (b : Bool) (k s : Nat) (left right : Board)
    (ok : Fits b k s (left ++ none :: right)) :
    CanBe b k s left right late ∧ CanBe b k s left right refused ↔
      0 < s ∧ votes (!b) (left ++ none :: right) < k := by
  rw [seat_late_iff, seat_refused_iff, fits_iff, fits_iff]
  rw [fits_iff] at ok
  simp [votes, missing] at ok ⊢
  omega


def CountVaries (b : Bool) (k s : Nat) (v : Board) : Prop :=
  ∃ h₁ h₂, erase h₁ = v ∧ erase h₂ = v ∧ Valid b k s h₁ ∧ Valid b k s h₂ ∧
    h₁.count refused < h₂.count refused

theorem count_varies_iff (b : Bool) (k s : Nat) (v : Board) :
    CountVaries b k s v ↔ 0 < missing v ∧ 0 < s ∧
      votes (!b) v + (missing v - s) < k := by
  constructor
  · rintro ⟨h₁, h₂, e₁, e₂, ok₁, ok₂, lt⟩
    have low := (count_iff b k s (h₁.count refused) v).mp ⟨h₁, e₁, ok₁, rfl⟩
    have high := (count_iff b k s (h₂.count refused) v).mp ⟨h₂, e₂, ok₂, rfl⟩
    omega
  · intro gap
    let f := missing v - s
    obtain ⟨h₁, e₁, ok₁, c₁⟩ := (count_iff b k s f v).mpr (by omega)
    obtain ⟨h₂, e₂, ok₂, c₂⟩ := (count_iff b k s (f+1) v).mpr (by omega)
    exact ⟨h₁, h₂, e₁, e₂, ok₁, ok₂, by omega⟩

def EveryBlankOpen (b : Bool) (k s : Nat) (v : Board) : Prop :=
  ∀ left right : Board, v = left ++ none :: right →
    CanBe b k s left right late ∧ CanBe b k s left right refused

theorem varying_leaves_each_open (b : Bool) (k s : Nat) (v : Board)
    (u : CountVaries b k s v) : EveryBlankOpen b k s v := by
  rw [count_varies_iff] at u
  rintro left right rfl
  apply (unresolved_seat_iff b k s left right ((fits_iff ..).mpr (by omega))).mpr
  omega

/-- Sharp criterion for knowing the answer while even the total number
    of refusals is unknown. Every individual blank is unresolved as well. -/
theorem verdict_without_count_iff (b : Bool) (k s : Nat) (v : Board) :
    Forced b k s v ∧ CountVaries b k s v ∧ EveryBlankOpen b k s v ↔
      0 < missing v ∧ 0 < s ∧
      votes (!b) v + (missing v - s) < k ∧ k < votes b v + (missing v - s) := by
  have any := varying_leaves_each_open b k s v
  rw [forced_iff, count_varies_iff] at *
  exact ⟨fun h => by omega, fun h => ⟨by omega, by omega, any (by omega)⟩⟩

/-! ## Five seats at midnight -/

/-- YY??? under two faults and two delays. A decision with neither
    the count nor the identity of the refusers available. -/
theorem three_silent_seats :
    Forced true 2 2 (panel 2 0 3) ∧ CountVaries true 2 2 (panel 2 0 3) ∧
      EveryBlankOpen true 2 2 (panel 2 0 3) := by
  rw [verdict_without_count_iff]
  decide

theorem exactly_one_or_two (r : Nat) :
    (∃ h, erase h = panel 2 0 3 ∧ Valid true 2 2 h ∧ h.count refused = r) ↔
    r = 1 ∨ r = 2 := by
  rw [count_iff, Bool.not_true]
  obtain ⟨_, z, w, _⟩ := panel_tallies 2 0 3
  omega

/-- A different run with a timely no loses the decision. Decrease the
    allowed delays by one, and it comes back with neither name known. -/
theorem one_more_no :
    Ambiguous 2 2 (panel 2 1 2) ∧ Forced true 2 1 (panel 2 1 2) ∧
    EveryBlankOpen true 2 1 (panel 2 1 2) ∧ ¬ CountVaries true 2 1 (panel 2 1 2) := by
  have ok : Forced true 2 1 (panel 2 1 2) := by rw [forced_iff]; decide
  refine ⟨by rw [ambiguous_iff]; decide, ok, ?_, by rw [count_varies_iff]; decide⟩
  intro left right eq
  have p := ok.1
  rw [eq] at p
  rw [unresolved_seat_iff _ _ _ _ _ p, ← eq]
  decide

/-- YYN? under k=2, s=1. Actual labels can change what we know here,
    despite the equality of the worst-case guarantees. -/
theorem fourth_chair :
    Ambiguous 2 1 (panel 2 1 1) ∧ CanResolve 2 1 (panel 2 1 1) := by
  have amb : Ambiguous 2 1 (panel 2 1 1) := by rw [ambiguous_iff]; decide
  exact ⟨amb, (resolve_iff _ _ _ amb).mpr (by decide)⟩

/-- Five seats and one possible delay. Across feasible classes with
    zero, one, two or three absences, only one absence defeats a guarantee. -/
theorem one_blank_is_hardest (w : Nat) (hw : w ≤ 3) :
    (∃ g, Correct (slice 5 w) 2 1 g) ↔ w ≠ 1 := by
  rw [fixed_missing_iff 5 2 1 w (by omega)]
  omega

/-! ## An executable enumeration for the opening experiment -/

def completions : Board → List History
  | [] => [[]]
  | some b :: t => (completions t).map (List.cons (vote b))
  | none :: t =>
    let cs := completions t
    cs.map (List.cons refused) ++ cs.map (List.cons late)

theorem completions_iff (h : History) (v : Board) :
    h ∈ completions v ↔ erase h = v := by
  induction v generalizing h with
  | nil =>
    cases h with
    | nil => simp [completions, erase]
    | cons m t => cases m <;> simp [completions, erase]
  | cons x v ih =>
    cases h with
    | nil => cases x <;> simp [completions, erase]
    | cons m t => cases x <;> cases m <;> simp [completions, erase, ih, and_comm] <;> grind

def histories (b : Bool) (k s : Nat) (v : Board) : List History :=
  (completions v).filter fun h => decide
    (h.count (vote (!b)) + h.count refused ≤ k ∧ h.count late ≤ s)

theorem histories_iff (h : History) (b : Bool) (k s : Nat) (v : Board) :
    h ∈ histories b k s v ↔ erase h = v ∧ Valid b k s h := by
  simp [histories, completions_iff, Valid]

theorem six_explanations :
    (histories true 2 2 (panel 2 0 3)).length = 6 ∧
    (histories true 2 2 (panel 2 0 3)).Nodup ∧
    histories false 2 2 (panel 2 0 3) = [] := by
  decide

end Deadline
