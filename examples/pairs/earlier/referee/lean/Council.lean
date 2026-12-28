import Std

/-!
# Who gets the veto?

One decision maker sees one labeled slot per authority, in a fixed order.
A true vote recommends release. A false vote recommends withholding.
There is an external truth bit. An accurate authority reports it.

k is a shared budget for lies and refusals. The original question has s = 0.
Optionally, s *additional* accurate votes can still be missing at the cutoff.
No identities can be forged. Counts have no probabilistic interpretation.
-/

namespace Council

abbrev Reply := Option Bool
abbrev Board := List Reply
abbrev Rule := Board → Bool

/-- Construct records one identity at a time. Budgets are upper bounds.
    Every arbitrary answer, including a refusal, spends one unit of k.
    An extra delay spends one unit of s and can only produce a blank. -/
inductive Possible (truth : Bool) : Nat → Nat → Board → Prop where
  | nil {k s} : Possible truth k s []
  | honest {k s v} : Possible truth k s v → Possible truth k s (some truth :: v)
  | fault {k s v} (r : Reply) : Possible truth k s v → Possible truth (k+1) s (r :: v)
  | late {k s v} : Possible truth k s v → Possible truth k (s+1) (none :: v)

def yes (v : Board) := v.count (some true)
def no (v : Board) := v.count (some false)
def blank (v : Board) := v.count none

theorem tally (v : Board) : yes v + no v + blank v = v.length := by
  unfold yes no blank
  induction v with
  | nil => rfl
  | cons r v ih =>
    rcases r with _ | (_ | _) <;> simp <;> omega

/-- The officer can test a proposed truth from the record alone.
    Disagreeing answers must be faults. Blanks may spend either budget. -/
theorem possible_iff (b : Bool) (k s : Nat) (v : Board) :
    Possible b k s v ↔
    v.count (some (!b)) ≤ k ∧ v.count (some (!b)) + blank v ≤ k + s := by
  unfold blank
  induction v generalizing k s with
  | nil => exact ⟨fun _ => by simp, fun _ => .nil⟩
  | cons r v ih =>
    constructor
    · intro p
      cases p with
      | honest p =>
        have hp := (ih _ _).mp p
        cases b <;> simp at hp ⊢ <;> omega
      | fault _ p =>
        have hp := (ih _ _).mp p
        rcases r with _ | (_ | _) <;> cases b <;> simp at hp ⊢ <;> omega
      | late p =>
        have hp := (ih _ _).mp p
        simp <;> omega
    · intro h
      cases r with
      | none =>
        simp at h
        cases s with
        | succ s => exact .late ((ih k s).mpr (by omega))
        | zero =>
          cases k with
          | zero => omega
          | succ k => exact .fault none ((ih k 0).mpr (by omega))
      | some a =>
        by_cases e : a = b
        · subst a
          apply Possible.honest
          apply (ih k s).mpr
          cases b <;> simp at h ⊢ <;> omega
        · have ha : a = !b := by cases a <;> cases b <;> simp_all
          subst a
          simp at h
          cases k with
          | zero => omega
          | succ k => exact .fault _ ((ih k s).mpr (by omega))

theorem safe_iff (k s : Nat) (v : Board) :
    Possible true k s v ↔ no v ≤ k ∧ no v + blank v ≤ k + s :=
  possible_iff true k s v

theorem unsafe_iff (k s : Nat) (v : Board) :
    Possible false k s v ↔ yes v ≤ k ∧ yes v + blank v ≤ k + s :=
  possible_iff false k s v

/-- The exact same named record can occur in both worlds. -/
def Ambiguous (k s : Nat) (v : Board) :=
  Possible true k s v ∧ Possible false k s v

theorem ambiguous_iff (k s : Nat) (v : Board) :
    Ambiguous k s v ↔ max (yes v) (no v) + (blank v - s) ≤ k := by
  unfold Ambiguous
  rw [safe_iff, unsafe_iff]
  omega

/-- A specific record, in a fixed identity order. -/
def panel (y z w : Nat) : Board :=
  List.replicate y (some true) ++ List.replicate z (some false) ++ List.replicate w none

@[simp] theorem panel_yes (y z w : Nat) : yes (panel y z w) = y := by
  simp [panel, yes, List.count_replicate]

@[simp] theorem panel_no (y z w : Nat) : no (panel y z w) = z := by
  simp [panel, no, List.count_replicate]

@[simp] theorem panel_blank (y z w : Nat) : blank (panel y z w) = w := by
  simp [panel, blank, List.count_replicate]

@[simp] theorem panel_length (y z w : Nat) : (panel y z w).length = y + z + w := by
  simp [panel, Nat.add_assoc]

/-- First assign at most k yes votes, then at most k no votes.
    Any seats left over are blank in both worlds. -/
def witness (n k : Nat) := panel (min n k) (min (n-k) k) (n-2*k)

theorem witness_length (n k : Nat) : (witness n k).length = n := by
  rw [witness, panel_length]
  omega

theorem witness_iff (n k s : Nat) : Ambiguous k s (witness n k) ↔ n ≤ 2*k+s := by
  rw [ambiguous_iff, witness, panel_yes, panel_no, panel_blank]
  omega

theorem collision_iff (n k s : Nat) :
    (∃ v : Board, v.length = n ∧ Ambiguous k s v) ↔ n ≤ 2*k+s := by
  constructor
  · rintro ⟨v, h, a⟩
    have sums := tally v
    rw [ambiguous_iff] at a
    omega
  · exact fun h => ⟨witness n k, witness_length n k, (witness_iff n k s).mpr h⟩

/-- A rule is allowed to inspect all the names and every blank. -/
def Correct (n k s : Nat) (rule : Rule) : Prop :=
  ∀ (v : Board), v.length = n → ∀ b, Possible b k s v → rule v = b

def quorum (q : Nat) (v : Board) : Bool := decide (q ≤ yes v)

/-- Both directions, even for q = 0, k > n or an empty panel. -/
theorem quorum_iff (n k s q : Nat) :
    Correct n k s (quorum q) ↔ k < q ∧ q + k + s ≤ n := by
  constructor
  · intro works
    have bad := works (panel (min n k) (n-k) 0) (by rw [panel_length]; omega)
      false ((unsafe_iff ..).mpr (by rw [panel_yes, panel_blank]; omega))
    have good := works (panel (n-(k+s)) 0 (min n (k+s))) (by rw [panel_length]; omega)
      true ((safe_iff ..).mpr (by rw [panel_no, panel_blank]; omega))
    rw [quorum, decide_eq_false_iff_not, panel_yes] at bad
    rw [quorum, decide_eq_true_eq, panel_yes] at good
    omega
  · rintro ⟨lo, hi⟩ v len b h
    have sum := tally v
    cases b with
    | false =>
      rw [unsafe_iff] at h
      rw [quorum, decide_eq_false_iff_not]
      omega
    | true =>
      rw [safe_iff] at h
      rw [quorum, decide_eq_true_eq]
      omega

/-- No voting rule, including identity-sensitive rules, can beat the bound. -/
theorem release_iff (n k s : Nat) :
    (∃ rule : Rule, Correct n k s rule) ↔ 2*k+s < n := by
  constructor
  · rintro ⟨rule, ok⟩
    apply Nat.lt_of_not_ge
    intro h
    obtain ⟨v, len, hs, hu⟩ := (collision_iff n k s).mpr h
    exact Bool.noConfusion ((ok v len true hs).symm.trans (ok v len false hu))
  · intro h
    exact ⟨quorum (k+1), (quorum_iff ..).mpr (by omega)⟩

/-- Main result with a single shared fault budget. -/
theorem authorities_iff (n k : Nat) :
    (∃ rule : Rule, Correct n k 0 rule) ↔ 2*k < n := release_iff n k 0

/-- A record with exactly w blanks can fool both worlds iff the
    available seats can split after accounting for forced refusals. -/
theorem fixed_blanks_iff (n k s w : Nat) :
    (∃ v : Board, v.length = n ∧ blank v = w ∧ Ambiguous k s v) ↔
    w ≤ n ∧ n - w + 2 * (w - s) ≤ 2*k := by
  constructor
  · rintro ⟨v, len, count, h⟩
    have sum := tally v
    rw [ambiguous_iff] at h
    omega
  · intro h
    refine ⟨panel ((n-w)/2) (n-w-(n-w)/2) w, ?_, panel_blank .., ?_⟩
    · rw [panel_length]
      omega
    · rw [ambiguous_iff, panel_yes, panel_no, panel_blank]
      omega

/-- On final boards with exactly w known refusals, majority of votes
    cast works precisely when any decoder can. If w > k the class is
    empty, so the universal claim holds vacuously. -/
theorem known_refusals_iff (n k w : Nat) (hw : w ≤ n) :
    (∃ rule : Rule, ∀ v : Board, v.length = n → blank v = w →
      ∀ b, Possible b k 0 v → rule v = b) ↔ 2*k < n + w := by
  constructor
  · rintro ⟨rule, good⟩
    apply Nat.lt_of_not_ge
    intro h
    obtain ⟨v, len, wv, a, b⟩ := (fixed_blanks_iff n k 0 w).mpr (by omega)
    exact Bool.noConfusion ((good v len wv true a).symm.trans (good v len wv false b))
  · intro gap
    refine ⟨fun v => decide (no v < yes v), ?_⟩
    intro v len wv b h
    have sum := tally v
    cases b
    · rw [unsafe_iff] at h
      rw [decide_eq_false_iff_not]
      omega
    · rw [safe_iff] at h
      rw [decide_eq_true_eq]
      omega

/-- Two yes, one no, one confirmed refusal. The same three votes with
    a fourth no are ambiguous. The two records are different scenarios. -/
theorem refusal_breaks_tie :
    Possible true 2 0 (panel 2 1 1) ∧ ¬Possible false 2 0 (panel 2 1 1) ∧
    Ambiguous 2 0 (panel 2 2 0) := by
  simp [safe_iff, unsafe_iff, ambiguous_iff]

/-! ## Listening without a clock

At a partial observation, every missing vote may still be on its way.
Votes already received remain fixed. The officer may adapt to their content.
Assume that every nonfaulty voter eventually replies. We reason about partial
and final snapshots. No upper bound on network delay is assumed.
-/

def Pending (b : Bool) (k : Nat) (v : Board) := Possible b k v.length v

theorem pending_iff (b : Bool) (k : Nat) (v : Board) :
    Pending b k v ↔ v.count (some (!b)) ≤ k := by
  rw [Pending, possible_iff]
  have h : blank v ≤ v.length := List.count_le_length
  omega

/-- None means wait. Inconsistent inputs are outside the specification. -/
def listen (k : Nat) (v : Board) : Option Bool :=
  if k < yes v then some true else if k < no v then some false else none

theorem listen_sound (b : Bool) (k : Nat) (v : Board) (p : Pending b k v) :
    listen k v = none ∨ listen k v = some b := by
  unfold listen
  rw [pending_iff] at p
  cases b
  · change yes v ≤ k at p
    split <;> simp <;> omega
  · change no v ≤ k at p
    split <;> simp <;> omega

/-- Every time we are still waiting, both truths explain exactly what
    has arrived. No guaranteed rule can commit earlier on that record. -/
theorem wait_iff (k : Nat) (v : Board) :
    listen k v = none ↔ Pending true k v ∧ Pending false k v := by
  rw [pending_iff, pending_iff]
  change listen k v = none ↔ no v ≤ k ∧ yes v ≤ k
  unfold listen
  split <;> simp_all <;> first | omega | split <;> simp_all <;> omega

/-- When all accurate replies have arrived, the listener has an answer,
    even if every faulty voter refuses to participate. -/
theorem listen_complete {k : Nat} {v : Board} (b : Bool)
    (enough : 2*k < v.length) (p : Possible b k 0 v) :
    listen k v = some b := by
  have sum := tally v
  cases b
  · rw [unsafe_iff] at p
    simp [listen, show ¬ k < yes v by omega, show k < no v by omega]
  · rw [safe_iff] at p
    simp [listen, show k < yes v by omega]

/-- A stricter job. Preselect m. Every final board must contain at least m
    replies. Decide correctly on *every* possible first m replies, even if
    the later votes would resolve a tie. Names of respondents are visible. -/
def FixedCount (n k m : Nat) (rule : Rule) : Prop :=
  (∀ v : Board, v.length = n → ∀ b, Possible b k 0 v → m ≤ yes v + no v) ∧
  (∀ v : Board, v.length = n → yes v + no v = m →
    ∀ b, Pending b k v → rule v = b)

theorem first_m_iff (n k m : Nat) :
    (∃ rule : Rule, FixedCount n k m rule) ↔ 2*k < m ∧ m+k ≤ n := by
  constructor
  · rintro ⟨rule, available, exactOnTime⟩
    have cap := available (panel (n-k) 0 (min k n)) (by rw [panel_length]; omega)
      true ((safe_iff ..).mpr (by rw [panel_no, panel_blank]; omega))
    rw [panel_yes, panel_no] at cap
    have gap : 2*k < m := by
      apply Nat.lt_of_not_ge
      intro h
      obtain ⟨v, len, w, ps, pu⟩ := (fixed_blanks_iff n k n (n-m)).mpr (by omega)
      have sum := tally v
      have atM : yes v + no v = m := by omega
      rw [← len] at ps pu
      exact Bool.noConfusion ((exactOnTime v len atM true ps).symm.trans
        (exactOnTime v len atM false pu))
    omega
  · rintro ⟨lo, hi⟩
    refine ⟨quorum (k+1), ?_, ?_⟩
    · intro v len b h
      have sum := tally v
      have h' := (possible_iff b k 0 v).mp h
      omega
    · intro v _ count b h
      rw [pending_iff] at h
      cases b
      · change yes v ≤ k at h
        rw [quorum, decide_eq_false_iff_not]
        omega
      · change no v ≤ k at h
        rw [quorum, decide_eq_true_eq]
        omega

theorem fixed_count_iff (n k : Nat) :
    (∃ m rule, FixedCount n k m rule) ↔ 3*k < n := by
  simp only [first_m_iff]
  constructor
  · rintro ⟨m, lo, hi⟩
    omega
  · exact fun h => ⟨2*k+1, by omega, by omega⟩

#guard witness 4 2 == panel 2 2 0
#guard witness 5 2 == panel 2 2 1
#guard listen 2 (panel 2 1 2) == none
#guard listen 2 (panel 3 0 2) == some true
#guard listen 2 (panel 2 3 0) == some false
#guard listen 2 (panel 3 2 0) == some true

end Council
