import Std

/-!
# Under the Thumb · The third council
Christopher D. Pang with Hearthline

A seat tells the common truth unless faulty. Up to k seats may lie or
refuse. Up to s other, accurate replies can miss the cutoff. After the
cutoff up to m *cast* replies can be covered. An erased reply has the
same public appearance as a genuine absence. Covers cannot forge votes.

Positions in a list are names in their fixed order. Later we give a second
officer only two counts, without even the exact roster size.
-/

namespace Thumb

abbrev Board := List (Option Bool)
def votes (b : Bool) (v : Board) := v.count (some b)
def blanks (v : Board) := v.count none

theorem tally (v : Board) : votes true v + votes false v + blanks v = v.length := by
  unfold votes blanks
  induction v with
  | nil => rfl
  | cons x v ih => rcases x with _ | (_ | _) <;> simp <;> omega

/-- Before the thumb moves, each blank is a refusal or a delay.
    A false answer costs a fault. An accurate answer need not cost one. -/
def Original (b : Bool) (k s : Nat) (u : Board) : Prop :=
  ∃ r d : Nat, r + d = blanks u ∧ votes (!b) u + r ≤ k ∧ d ≤ s

/-- Exactly t changes, each from a cast reply to a blank. -/
inductive Covers : Nat → Board → Board → Prop where
  | nil : Covers 0 [] []
  | keep {t u v} (x : Option Bool) : Covers t u v → Covers t (x :: u) (x :: v)
  | hide {t u v} (b : Bool) : Covers t u v → Covers (t+1) (some b :: u) (none :: v)

/-- Only the public board v is available to the rule. -/
def Fits (b : Bool) (k s m : Nat) (v : Board) : Prop :=
  ∃ t u, t ≤ m ∧ Original b k s u ∧ Covers t u v

theorem cover_effect {t : Nat} {u v : Board} (c : Covers t u v) (b : Bool) :
    u.length = v.length ∧ blanks v = blanks u + t ∧ votes b v ≤ votes b u := by
  unfold blanks votes
  induction c with
  | nil => simp
  | keep x _ ih => rcases x with _ | (_ | _) <;> cases b <;> simp at * <;> omega
  | hide x _ ih => cases x <;> cases b <;> simp at * <;> omega

/-- Any t public blanks can be explained by t hidden accurate votes.
    The proof chooses a particular set of t positions. -/
theorem restore (b : Bool) (v : Board) (t : Nat) (ht : t ≤ blanks v) :
    ∃ u, Covers t u v ∧ votes (!b) u = votes (!b) v := by
  induction v generalizing t with
  | nil =>
    have e : t = 0 := by simpa [blanks] using ht
    subst t
    exact ⟨[], .nil, rfl⟩
  | cons x v ih =>
    cases x with
    | some a =>
      obtain ⟨u, c, eq⟩ := ih t (by simpa [blanks] using ht)
      refine ⟨_, .keep _ c, ?_⟩
      cases a <;> cases b <;> simp [votes] at * <;> omega
    | none =>
      cases t with
      | zero =>
        obtain ⟨u, c, eq⟩ := ih 0 (Nat.zero_le _)
        exact ⟨_, .keep _ c, by simpa [votes] using eq⟩
      | succ t =>
        obtain ⟨u, c, eq⟩ := ih t (by simpa [blanks] using ht)
        refine ⟨_, .hide b c, ?_⟩
        cases b <;> simpa [votes] using eq

/-- Exact feasible counts of covers, with arbitrary hidden vote values.
    A covered lie is allowed. It is never cheaper than a covered truth. -/
theorem exact_covers_iff (b : Bool) (k s t : Nat) (v : Board) :
    (∃ u, Original b k s u ∧ Covers t u v) ↔
      t ≤ blanks v ∧ votes (!b) v + (blanks v - (s+t)) ≤ k := by
  constructor
  · rintro ⟨u, ⟨r, d, e, h, l⟩, c⟩
    have effect := cover_effect c (!b)
    omega
  · rintro ⟨ht, budget⟩
    obtain ⟨u, c, eq⟩ := restore b v t ht
    have effect := cover_effect c (!b)
    exact ⟨u, ⟨blanks u - s, min s (blanks u), by omega, by omega, by omega⟩, c⟩

theorem fits_iff (b : Bool) (k s m : Nat) (v : Board) :
    Fits b k s m v ↔ votes (!b) v + (blanks v - (s+m)) ≤ k := by
  constructor
  · rintro ⟨t, u, tm, ok, c⟩
    have h := (exact_covers_iff b k s t v).mp ⟨u, ok, c⟩
    omega
  · intro h
    obtain ⟨u, ok, c⟩ := (exact_covers_iff b k s (min m (blanks v)) v).mpr (by omega)
    exact ⟨_, u, Nat.min_le_left .., ok, c⟩

/-- Observational equivalence holds for each named board and each truth. -/
theorem delay_equivalence (b : Bool) (k s m : Nat) (v : Board) :
    Fits b k s m v ↔ Original b k (s+m) v := by
  rw [fits_iff, Original]
  constructor
  · intro h
    exact ⟨blanks v - (s+m), min (s+m) (blanks v), by omega, by omega, by omega⟩
  · rintro ⟨r, d, eq, hr, hd⟩
    omega

def Forced (b : Bool) (k s m : Nat) (v : Board) :=
  Fits b k s m v ∧ ¬ Fits (!b) k s m v

def Ambiguous (k s m : Nat) (v : Board) :=
  Fits true k s m v ∧ Fits false k s m v

theorem forced_iff (b : Bool) (k s m : Nat) (v : Board) :
    Forced b k s m v ↔ votes (!b) v + (blanks v - (s+m)) ≤ k ∧
      k < votes b v + (blanks v - (s+m)) := by
  rw [Forced, fits_iff, fits_iff, Bool.not_not]
  omega

theorem ambiguous_iff (k s m : Nat) (v : Board) :
    Ambiguous k s m v ↔ max (votes true v) (votes false v) + (blanks v - (s+m)) ≤ k := by
  simp only [Ambiguous, fits_iff, Bool.not_true, Bool.not_false]
  omega

/-- Increasing the possible interference cannot create certainty from a tie. -/
theorem more_cover (k s m m' : Nat) (v : Board) (le : m ≤ m')
    (tie : Ambiguous k s m v) : Ambiguous k s m' v := by
  rw [ambiguous_iff] at *
  omega

/-! ## One board, one class of boards, or all boards -/

def panel (y z w : Nat) : Board :=
  List.replicate y (some true) ++ List.replicate z (some false) ++ List.replicate w none

theorem panel_counts (y z w : Nat) :
    votes true (panel y z w) = y ∧ votes false (panel y z w) = z ∧
    blanks (panel y z w) = w ∧ (panel y z w).length = y + z + w := by
  simp [panel, votes, blanks, List.count_replicate, Nat.add_assoc]

def Correct (scope : Board → Prop) (k s m : Nat) (f : Board → Bool) : Prop :=
  ∀ v, scope v → ∀ b, Fits b k s m v → f v = b

def majority (v : Board) : Bool := decide (votes false v < votes true v)

def size (n : Nat) (v : Board) := v.length = n
def slice (n w : Nat) (v : Board) := v.length = n ∧ blanks v = w

/-- Even an arbitrary rule that uses all the names must resolve any
    two worlds that leave the same board. Majority suffices if any rule does. -/
theorem solvable_iff (scope : Board → Prop) (k s m : Nat) :
    (∃ f, Correct scope k s m f) ↔ ∀ v, scope v → ¬ Ambiguous k s m v := by
  constructor
  · rintro ⟨f, ok⟩ v hv ⟨hy, hn⟩
    exact Bool.noConfusion ((ok v hv true hy).symm.trans (ok v hv false hn))
  · intro unique
    refine ⟨majority, ?_⟩
    intro v hv b hb
    have h := unique v hv
    rw [ambiguous_iff] at h
    rw [fits_iff] at hb
    cases b <;> simp only [Bool.not_false, Bool.not_true, majority, decide_eq_true_eq,
      decide_eq_false_iff_not] at * <;> omega

theorem slice_nonempty_iff (n w k s m : Nat) :
    (∃ v b, slice n w v ∧ Fits b k s m v) ↔ w ≤ n ∧ w ≤ k+s+m := by
  constructor
  · rintro ⟨v, b, ⟨len, count⟩, hb⟩
    have sum := tally v
    rw [fits_iff] at hb
    omega
  · intro h
    obtain ⟨_, hz, hw, hn⟩ := panel_counts (n-w) 0 w
    refine ⟨panel (n-w) 0 w, true, ⟨by omega, hw⟩, ?_⟩
    rw [fits_iff, Bool.not_true, hz, hw]
    omega

/-- The lower bound uses an explicit balanced record, in fixed seat order. -/
theorem fixed_blanks_iff (n w k s m : Nat) (hw : w ≤ n) :
    (∃ f, Correct (slice n w) k s m f) ↔ 2*k < n-w + 2*(w-(s+m)) := by
  rw [solvable_iff]
  constructor
  · intro ok
    let y := (n-w)/2
    let z := n-w-y
    obtain ⟨hy, hz, he, hn⟩ := panel_counts y z w
    have nt := ok (panel y z w) ⟨by omega, he⟩
    rw [ambiguous_iff, hy, hz, he] at nt
    omega
  · rintro gap v ⟨len, miss⟩ amb
    have sum := tally v
    rw [ambiguous_iff] at amb
    omega

/-- The recipient only needs a threshold on surviving yes votes. -/
def release (k : Nat) (v : Board) : Bool := decide (k < votes true v)

theorem threshold_works (n k s m : Nat) (gap : 2*k+s+m < n) :
    Correct (size n) k s m (release k) := by
  intro v hv b hb
  have sum := tally v
  unfold size at hv
  rw [fits_iff] at hb
  cases b <;> simp only [Bool.not_false, Bool.not_true, release,
    decide_eq_true_eq, decide_eq_false_iff_not] at * <;> omega

/-- Sharp for every n, including n = 0 and oversized budgets. -/
theorem thumb_iff (n k s m : Nat) :
    (∃ f, Correct (size n) k s m f) ↔ 2*k+s+m < n := by
  constructor
  · rintro ⟨f, ok⟩
    have h := (fixed_blanks_iff n (min n (s+m)) k s m (Nat.min_le_left ..)).mp
      ⟨f, fun v hv => ok v hv.1⟩
    omega
  · exact fun gap => ⟨_, threshold_works n k s m gap⟩

/-! ## Only the two counts arrive. How much roster information is needed? -/

/-- A public selection policy allows some family of sizes. The officer
    sees neither identities, blanks, nor the actual number of seats. -/
def CountsFit (allowed : Nat → Prop) (b : Bool) (k s m y z : Nat) : Prop :=
  ∃ v, allowed v.length ∧ votes true v = y ∧ votes false v = z ∧ Fits b k s m v

def badVotes (b : Bool) (y z : Nat) := if b then z else y

theorem counts_iff (allowed : Nat → Prop) (b : Bool) (k s m y z : Nat) :
    CountsFit allowed b k s m y z ↔
      ∃ n, allowed n ∧ y+z ≤ n ∧ badVotes b y z + (n-(y+z+s+m)) ≤ k := by
  constructor
  · rintro ⟨v, hv, rfl, rfl, hb⟩
    have sum := tally v
    rw [fits_iff] at hb
    refine ⟨_, hv, by omega, ?_⟩
    cases b <;> simp only [badVotes, Bool.not_true, Bool.not_false, ite_true,
      Bool.false_eq_true, ite_false] at * <;> omega
  · rintro ⟨n, hn, len, bound⟩
    obtain ⟨hy, hz, hw, hl⟩ := panel_counts y z (n-(y+z))
    have e : (panel y z (n-(y+z))).length = n := by omega
    refine ⟨_, e.symm ▸ hn, hy, hz, ?_⟩
    rw [fits_iff, hw]
    cases b <;> simp [badVotes, hy, hz] at * <;> omega

/-- Of all sizes that could accommodate the visible replies, the
    smallest permitted size already realizes every possible truth. -/
theorem smallest_iff (allowed : Nat → Prop) (b : Bool) (k s m y z n : Nat)
    (ok : allowed n) (room : y+z ≤ n)
    (least : ∀ j, allowed j → y+z ≤ j → n ≤ j) :
    CountsFit allowed b k s m y z ↔ badVotes b y z + (n-(y+z+s+m)) ≤ k := by
  rw [counts_iff]
  constructor
  · rintro ⟨j, hj, cap, cost⟩
    have h := least j hj cap
    omega
  · exact fun h => ⟨n, ok, room, h⟩

def CountsCorrect (allowed : Nat → Prop) (k s m : Nat) (f : Nat → Nat → Bool) :=
  ∀ y z b, CountsFit allowed b k s m y z → f y z = b

/-- The same rule covers every size the policy can choose. Exact
    membership and the realized number of voters need never be sent. -/
theorem unknown_size_iff (allowed : Nat → Prop) (k s m : Nat) :
    (∃ f, CountsCorrect allowed k s m f) ↔ ∀ n, allowed n → 2*k+s+m < n := by
  constructor
  · rintro ⟨f, ok⟩ n hn
    apply (thumb_iff ..).mp
    refine ⟨fun v => f (votes true v) (votes false v), ?_⟩
    intro v len b hb
    exact ok _ _ b ⟨v, (show v.length = n from len).symm ▸ hn, rfl, rfl, hb⟩
  · intro floor
    refine ⟨fun y _ => decide (k < y), ?_⟩
    rintro y z b ⟨v, allowed_v, rfl, rfl, p⟩
    exact threshold_works _ _ _ _ (floor _ allowed_v) v rfl b p

theorem same_replies :
    Forced true 2 1 0 (panel 2 1 2) ∧
    Ambiguous 2 1 1 (panel 2 1 2) ∧ Forced true 2 1 1 (panel 2 1 3) := by
  rw [forced_iff, ambiguous_iff, forced_iff]
  decide

theorem six_vs_seven :
    Ambiguous 2 1 1 (panel 2 2 2) ∧ Correct (size 7) 2 1 1 (release 2) := by
  exact ⟨by rw [ambiguous_iff]; decide, threshold_works 7 2 1 1 (by decide)⟩

end Thumb
