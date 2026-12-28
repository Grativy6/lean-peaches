import Std

/-!
# The Blind Review
Christopher D. Pang with Hearthline · A sequel to The Open Draw

A public ring has N names and a panel has r seats, 2 ≤ r ≤ N.
Only one question is being audited. Did the leader sit immediately before
the r − 1 followers in clockwise order?

Two independent observers see the same real seating. One sees the leader i.
The other sees an ordered block of r − 1 consecutive followers, so can read
off the name j just before that block. The leader cannot also be a follower.
We must accept exactly i = j, including across the end of the ring.

Each observer sends one message determined by their own observation. Both
codes are public. The checker sees just the two messages. There is no private
common input, vote record or conversation in this experiment. Message counts
refer to distinguishable labels, not the lengths of variable-length strings.

The main result is review_iff. Put h = N + 1 − r, q = N / h (floor division).
Each side needs at least ceil(N/q) labels, and that many suffice together.
At N ≥ 2r − 1 each message alone identifies its sender's whole observation.
The public can receive a single verdict if it trusts the checker. No verdict
about seating certifies the fairness of the draw or the fidelity of the input.
-/

namespace BlindReview

def Spaced {N : Nat} {α : Type} (h : Nat) (c : Fin N → α) : Prop :=
  ∀ i j, i.val < j.val → c i = c j →
    h ≤ j.val - i.val ∧ h ≤ N + i.val - j.val

/-- Distance from the predecessor of the observed block to the actual leader. -/
def steps {N : Nat} (j i : Fin N) : Nat :=
  if j.val ≤ i.val then i.val - j.val else N + i.val - j.val

/-- Distances 1 through r − 1 would put a person in two seats. -/
def Possible {N : Nat} (r : Nat) (i j : Fin N) : Prop :=
  i = j ∨ r ≤ steps j i

def Exact {N : Nat} {α β : Type} (r : Nat) (a : Fin N → α) (b : Fin N → β)
    (check : α → β → Bool) : Prop :=
  ∀ i j, Possible r i j → (check (a i) (b j) = true ↔ i = j)

def CanReview (N r u v : Nat) : Prop :=
  ∃ (a : Fin N → Fin u) (b : Fin N → Fin v) (check : Fin u → Fin v → Bool),
    Exact r a b check

/-- A feasible crossed seating must look different from BOTH valid seatings. -/
theorem separate {N r : Nat} {α β : Type} {a : Fin N → α} {b : Fin N → β}
    {check : α → β → Bool} (ok : Exact r a b check)
    {i j : Fin N} (ne : i ≠ j) (pair : Possible r i j) :
    a i ≠ a j ∧ b i ≠ b j := by
  have fail := fun p => ne ((ok i j pair).mp p)
  constructor
  · intro e
    apply fail
    rw [e]
    exact (ok j j (Or.inl rfl)).mpr rfl
  · intro e
    apply fail
    rw [← e]
    exact (ok i i (Or.inl rfl)).mpr rfl

/-- If the same label is reused, both possible ways to cross the two draws
    must be ruled out by the no-duplicates promise. -/
theorem spacing {N r : Nat} {α β : Type} {a : Fin N → α} {b : Fin N → β}
    {check : α → β → Bool} (ok : Exact r a b check) :
    Spaced (N+1-r) a ∧ Spaced (N+1-r) b := by
  have gaps : ∀ i j : Fin N, i.val < j.val → (a i = a j ∨ b i = b j) →
      N+1-r ≤ j.val - i.val ∧ N+1-r ≤ N + i.val - j.val := by
    intro i j lt e
    have ne : i ≠ j := by omega
    have x : steps j i < r := by
      apply Classical.byContradiction
      intro h
      obtain ⟨ha, hb⟩ := separate ok ne (Or.inr (by omega))
      exact e.elim ha hb
    have y : steps i j < r := by
      apply Classical.byContradiction
      intro h
      obtain ⟨ha, hb⟩ := separate ok (Ne.symm ne) (Or.inr (by omega))
      exact e.elim (Ne.symm ha) (Ne.symm hb)
    simp only [steps, ite_eq_right (Nat.not_le.mpr lt), ite_eq_left (Nat.le_of_lt lt)] at x y
    omega
  exact ⟨fun i j lt e => gaps i j lt (.inl e), fun i j lt e => gaps i j lt (.inr e)⟩

/-- Conversely, a code with these gaps works on both sides by comparing labels. -/
theorem compare_spaced {N r : Nat} {α : Type} [DecidableEq α] {c : Fin N → α}
    (sp : Spaced (N+1-r) c) : Exact r c c (fun x y => decide (x = y)) := by
  intro i j poss
  simp only [decide_eq_true_eq]
  refine ⟨fun e => ?_, fun e => congrArg c e⟩
  rcases poss with h | h
  · exact h
  unfold steps at h
  split at h
  · by_cases lt : j.val < i.val
    · have := sp j i lt e.symm
      omega
    omega
  · have := sp i j (by omega) e
    omega

/-- At the large-ring threshold there is no room to repeat even one label. -/
theorem public_names {N r : Nat} {α β : Type} {a : Fin N → α} {b : Fin N → β}
    {check : α → β → Bool} (ok : Exact r a b check) (wide : 2*r ≤ N+1) :
    Function.Injective a ∧ Function.Injective b := by
  have inj : ∀ {γ : Type} {c : Fin N → γ}, Spaced (N+1-r) c → Function.Injective c := by
    intro γ c sp i j e
    by_cases lt : i.val < j.val
    · have := sp i j lt e
      omega
    by_cases gt : j.val < i.val
    · have := sp j i gt e.symm
      omega
    omega
  exact ⟨inj (spacing ok).1, inj (spacing ok).2⟩

/-! ## How many starts can share one report? -/

/-- A sorted list of starts with one report spans at least one gap per step. -/
private theorem span_bound {N h : Nat} {α : Type} {c : Fin N → α}
    (good : Spaced h c) (a : Fin N) (xs : List (Fin N))
    (sorted : (a :: xs).Pairwise (· < ·)) (same : ∀ i ∈ xs, c a = c i) :
    ∃ z ∈ a :: xs, a.val + xs.length * h ≤ z.val := by
  induction xs generalizing a with
  | nil => exact ⟨a, by simp, by simp⟩
  | cons b bs ih =>
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp sorted
    have eq := same b (by simp)
    have ab : a.val < b.val := before b (by simp)
    have gap := (good a b ab eq).1
    obtain ⟨z, hz, dist⟩ := ih b rest fun i hi =>
      eq.symm.trans (same i (List.mem_cons_of_mem b hi))
    refine ⟨z, List.mem_cons_of_mem a hz, ?_⟩
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- The closing gap from the last start back to the first counts too. -/
private theorem one_report {N h : Nat} {α : Type} {c : Fin N → α}
    (hpos : 0 < h) (hN : h ≤ N) (good : Spaced h c)
    (xs : List (Fin N)) (sorted : xs.Pairwise (· < ·))
    (u : α) (same : ∀ i ∈ xs, c i = u) : xs.length ≤ N / h := by
  apply (Nat.le_div_iff_mul_le hpos).mpr
  cases xs with
  | nil => simp
  | cons a tail =>
    have eq : ∀ i ∈ tail, c a = c i := fun i hi =>
      (same a (by simp)).trans (same i (List.mem_cons_of_mem a hi)).symm
    obtain ⟨z, hz, dist⟩ := span_bound good a tail sorted eq
    rw [List.length_cons, Nat.succ_mul]
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · have before : a.val < z.val := (List.pairwise_cons.mp sorted).1 z hz
      have closing := (good a z before (eq z hz)).2
      omega

/-- Remove one possible report at a time and charge it at most N / h starts. -/
private theorem report_capacity {N h m : Nat} (hpos : 0 < h) (hN : h ≤ N)
    (c : Fin N → Fin m) (good : Spaced h c)
    (us : List (Fin m)) (xs : List (Fin N)) (sorted : xs.Pairwise (· < ·))
    (covers : ∀ i ∈ xs, c i ∈ us) : xs.length ≤ us.length * (N / h) := by
  induction us generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons a tail => exact (List.not_mem_nil (covers a (by simp))).elim
  | cons u us ih =>
    let p := fun i => decide (c i = u)
    have part := List.length_eq_countP_add_countP (l := xs) p
    simp only [List.countP_eq_length_filter] at part
    have first := one_report hpos hN good _ (sorted.filter p) u fun i hi =>
      of_decide_eq_true (List.mem_filter.mp hi).2
    have rest := ih _ (sorted.filter (fun i => decide (¬p i = true))) fun i hi => by
      obtain ⟨mem, diff⟩ := List.mem_filter.mp hi
      have ne : c i ≠ u := by simpa [p] using diff
      exact (List.mem_cons.mp (covers i mem)).resolve_left ne
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem lower_bound {N h m : Nat} (hpos : 0 < h) (hN : h ≤ N)
    (c : Fin N → Fin m) (good : Spaced h c) : N ≤ m * (N / h) := by
  simpa only [List.length_finRange] using
    report_capacity hpos hN c good (List.finRange m) (List.finRange N)
      (List.pairwise_lt_finRange N) (fun i _ => List.mem_finRange (c i))


/-! ## Construct the reports -/

/-- Two positions in one bucket of width q are less than q apart. -/
theorem same_bucket {x y q : Nat} (pos : 0 < q) (e : x / q = y / q) :
    x < y + q ∧ y < x + q := by
  have xlo := Nat.div_mul_le_self x q
  have ylo := Nat.div_mul_le_self y q
  have xhi := Nat.lt_div_mul_add (a := x) pos
  have yhi := Nat.lt_div_mul_add (a := y) pos
  rw [e] at xlo xhi
  omega

/-- Move at least q places in either direction and the bucket must change. -/
theorem bucket_changes {N x z q : Nat} (pos : 0 < q) (lo : q ≤ z) (hi : z+q ≤ N) :
    (x % N) / q ≠ ((x+z) % N) / q := by
  intro e
  rw [← Nat.mod_add_mod] at e
  have hx := Nat.mod_lt x (show 0 < N by omega)
  have b := same_bucket pos e
  by_cases lt : x % N + z < N
  · rw [Nat.mod_eq_of_lt lt] at b
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : x % N + z ≥ N),
        Nat.mod_eq_of_lt (by omega : x % N + z - N < N)] at b
    omega

def label (N q i : Nat) : Nat := (q * i % N) / q

theorem short_arc {N h q i d : Nat} (pos : 0 < q) (fit : q*h ≤ N)
    (hd : 0 < d) (small : d < h) : label N q i ≠ label N q (i+d) := by
  unfold label
  rw [Nat.mul_add]
  apply bucket_changes pos
  · simpa using Nat.mul_le_mul_left q (show 1 ≤ d from hd)
  · simpa [Nat.mul_add] using Nat.le_trans (Nat.mul_le_mul_left q (show d+1 ≤ h from small)) fit

/-- Multiply by q around the circle, then group consecutive residues by q. -/
theorem label_spacing {N h q : Nat} (pos : 0 < q) (fit : q*h ≤ N) :
    Spaced h (fun i : Fin N => label N q i.val) := by
  intro i j lt e
  change label N q i.val = label N q j.val at e
  constructor
  · apply Classical.byContradiction
    intro bad
    have hh := short_arc (i := i.val) (d := j.val-i.val) pos fit (by omega) (by omega)
    rw [Nat.add_sub_of_le (Nat.le_of_lt lt)] at hh
    exact hh e
  · apply Classical.byContradiction
    intro bad
    have hh := short_arc (i := j.val) (d := N+i.val-j.val) pos fit (by omega) (by omega)
    rw [Nat.add_sub_of_le (show j.val ≤ N+i.val by omega), Nat.add_comm N] at hh
    apply hh
    rw [← e]
    unfold label
    rw [Nat.mul_add, Nat.add_mul_mod_self_right]

theorem label_fits {N q m : Nat} (npos : 0 < N) (pos : 0 < q) (cap : N ≤ m*q)
    (i : Fin N) : label N q i.val < m :=
  (Nat.div_lt_iff_lt_mul pos).mpr (Nat.lt_of_lt_of_le (Nat.mod_lt _ npos) cap)

theorem build {N r u v : Nat} (hr : 2 ≤ r) (hn : r ≤ N)
    (left : N ≤ u * (N / (N+1-r))) (right : N ≤ v * (N / (N+1-r))) :
    CanReview N r u v := by
  let q := N / (N+1-r)
  have np : 0 < N := by omega
  have qp : 0 < q := Nat.div_pos (by omega) (by omega)
  have sp := label_spacing qp (Nat.div_mul_le_self N (N+1-r))
  refine ⟨fun i => ⟨label N q i.val, label_fits np qp left i⟩,
          fun j => ⟨label N q j.val, label_fits np qp right j⟩,
          fun x y => decide (x.val = y.val), ?_⟩
  exact compare_spaced sp

/-! ## The sharp answer -/

/-- Ceiling form of the exact minimum per reviewer. -/
def minimum (N r : Nat) := (N-1) / (N / (N+1-r)) + 1

theorem enough_labels {N r m : Nat} (hr : 2 ≤ r) (hn : r ≤ N) :
    minimum N r ≤ m ↔ N ≤ m * (N / (N+1-r)) := by
  have qp : 0 < N / (N+1-r) := Nat.div_pos (by omega) (by omega)
  unfold minimum
  rw [← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul qp]
  omega

/-- Different message alphabets are allowed. More room on one side never
    compensates for a shortage on the other. -/
theorem review_iff {N r u v : Nat} (hr : 2 ≤ r) (hn : r ≤ N) :
    CanReview N r u v ↔ minimum N r ≤ u ∧ minimum N r ≤ v := by
  rw [enough_labels hr hn, enough_labels hr hn]
  constructor
  · rintro ⟨a, b, check, ok⟩
    exact ⟨lower_bound (by omega) (by omega) a (spacing ok).1,
           lower_bound (by omega) (by omega) b (spacing ok).2⟩
  · rintro ⟨l, s⟩
    exact build hr hn l s

/-- Exactly the ring threshold from The Open Draw, now for a different question. -/
theorem full_iff {N r : Nat} (hr : 2 ≤ r) (hn : r ≤ N) :
    minimum N r = N ↔ 2*r ≤ N+1 := by
  have hp : 0 < N+1-r := by omega
  have hq : 0 < N / (N+1-r) := Nat.div_pos (by omega) hp
  by_cases wide : 2*r ≤ N+1
  · have small : N / (N+1-r) < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have one : N / (N+1-r) = 1 := by omega
    unfold minimum
    rw [one,Nat.div_one]
    omega
  · have two : 2 ≤ N / (N+1-r) := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have less : minimum N r ≤ N-1 := by
      apply (enough_labels hr hn).mpr
      have := Nat.mul_le_mul_left (N-1) two
      omega
    omega

theorem four_names (u v : Nat) :
    CanReview 4 3 u v ↔ 2 ≤ u ∧ 2 ≤ v := review_iff (by decide) (by decide)

theorem five_names (u v : Nat) :
    CanReview 5 3 u v ↔ 5 ≤ u ∧ 5 ≤ v := review_iff (by decide) (by decide)

/-- A leads C's block. At four names it repeats A, at five it seats A,D,E.
    The old two-label rule accepts the five-name violation. -/
theorem old_rule_fails :
    ¬ Possible 3 (0 : Fin 4) 2 ∧ Possible 3 (0 : Fin 5) 2 ∧
    (0 : Fin 5) ≠ 2 ∧ label 4 2 0 = label 4 2 2 ∧ label 5 1 0 ≠ label 5 1 2 := by
  unfold Possible steps label
  decide

/-! ## What did the checker see? -/

/-- A trusted observer who sees both parts can send a single verdict.
    At five names one constant message cannot answer the same question. -/
def Joint {N : Nat} {α : Type} (r : Nat) (report : Fin N → Fin N → α)
    (read : α → Bool) : Prop :=
  ∀ i j, Possible r i j → (read (report i j) = true ↔ i = j)

theorem one_verdict (N r : Nat) :
    Joint (N := N) r (fun i j => decide (i = j)) id := by
  intro i j _
  simp

theorem no_constant (a : Unit → Bool) :
    ¬ Joint (N := 5) 3 (fun _ _ => ()) a := by
  intro ok
  have p := (ok 0 0 (Or.inl rfl)).mpr rfl
  exact old_rule_fails.2.2.1 ((ok 0 2 old_rule_fails.2.1).mp p)

/-- A report is sufficient exactly when no two allowed observations with
    different compliance answers can give the same report. Existence here
    is mathematical. The constructive ring checker above only uses equality. -/
theorem joint_iff {N r : Nat} {α : Type} (report : Fin N → Fin N → α) :
    (∃ read, Joint r report read) ↔
    ∀ i j, Possible r i j → ∀ k l, Possible r k l →
      report i j = report k l → (i = j ↔ k = l) := by
  constructor
  · rintro ⟨read, ok⟩ i j ij k l kl eq
    rw [← ok i j ij, ← ok k l kl, eq]
  · intro sep
    classical
    refine ⟨fun z => decide (∃ k, report k k = z), ?_⟩
    intro i j ij
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨k, h⟩
      exact (sep k k (Or.inl rfl) i j ij h).mp rfl
    · rintro rfl
      exact ⟨i, rfl⟩

/-- Two independent observers can also check adjacent links of a triple.
    If they genuinely see the same middle seat, one bit from each suffices.
    The observers here each see two places. This changes their inputs. -/
theorem two_links {α : Type} [DecidableEq α] (next : α → α) (a b c : α) :
    (decide (next a = b) && decide (next b = c)) = true ↔
      next a = b ∧ next b = c := by simp

/-- Without the common middle, A→B and D→E both pass on a five-name ring.
    Those two observations cannot describe one three-person chain. -/
theorem two_rooms :
    let next := fun n : Nat => (n+1) % 5
    next 0 = 1 ∧ next 3 = 4 ∧ ¬ ∃ b, next 0 = b ∧ next b = 4 := by
  dsimp
  omega

/-! ## Can a public vote authenticate its own draw? -/

/-- At five names we can show the public even the entire set of participants.
    The leader votes against the truth, B's reply is covered, and any other
    follower votes the truth. Here j denotes the person just before the block. -/
def seated (i j x : Fin 5) : Bool :=
  decide (x = i ∨ steps j x = 1 ∨ steps j x = 2)

def board (i j : Fin 5) (truth : Bool) (x : Fin 5) : Option Bool :=
  if !seated i j x || x.val == 1 then none
  else some (if x == i then !truth else truth)

/-- A leads B,C legally. C leads A,B illegally. Both select the same people
    and leave the same votes. The common truth can even be opposite. -/
theorem same_roll :
    Possible 3 (0 : Fin 5) 0 ∧ Possible 3 (2 : Fin 5) 4 ∧
    (2 : Fin 5) ≠ 4 ∧ seated 0 0 = seated 2 4 ∧
    board 0 0 true = board 2 4 false ∧
    board 0 0 true 0 = some false ∧ board 0 0 true 2 = some true := by
  refine ⟨Or.inl rfl, Or.inr ?_, by decide, ?_, ?_, by decide, by decide⟩
  · decide
  · funext x
    exact (by decide : ∀ y, seated 0 0 y = seated 2 4 y) x
  · funext x
    exact (by decide : ∀ y, board 0 0 true y = board 2 4 false y) x

/-- Even an arbitrarily long extra story cannot help if either world is
    allowed to offer the very same story. A real audit needs some observation
    that is tied to the event. -/
theorem unbound_story {α : Type} (accept : (Fin 5 → Bool) → (Fin 5 → Option Bool) → α → Bool)
    (canPass : ∃ msg, accept (seated 0 0) (board 0 0 true) msg = true) :
    ∃ msg, accept (seated 2 4) (board 2 4 false) msg = true := by
  obtain ⟨_, _, _, names, votes, _⟩ := same_roll
  rw [← names, ← votes]
  exact canPass

end BlindReview
