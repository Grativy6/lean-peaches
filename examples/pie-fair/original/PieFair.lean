import Std

/-!
# The pie fair

There are n > 0 stalls. The sign at i < n reports x i + x (i+1).
Entry n repeats entry 0. All indices beyond that are immaterial.
The only public inputs of the decoder are n and the signs r.
-/

namespace PieFair

abbrev Row := Nat → Int

def Fits (n : Nat) (r x : Row) : Prop :=
  (∀ i < n, 0 ≤ x i) ∧
  (∀ i < n, x i + x (i+1) = r i) ∧ x n = x 0

def walk (r : Row) (t : Int) : Row
  | 0 => t
  | i+1 => r i - walk r t i

theorem forced {n : Nat} {r x : Row} (hx : Fits n r x) :
    ∀ i ≤ n, x i = walk r (x 0) i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have h := hx.2.1 i (by omega)
    rw [walk, ← ih (by omega)]
    omega

theorem alternate (r : Row) (t : Int) (i : Nat) :
    walk r t i = if i % 2 = 0 then walk r 0 i + t else walk r 0 i - t := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    simp only [walk, ih]
    split <;> split <;> omega

structure Window where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def Inside (b : Window) (t : Int) : Prop := b.lo ≤ t ∧ t ≤ b.hi

/-- Collect the nonnegativity constraints. Sign 0 supplies an initial upper bound. -/
def bounds (r : Row) : Nat → Window
  | 0 => ⟨0, r 0⟩
  | i+1 =>
    let b := bounds r i
    let c := walk r 0 i
    if i % 2 = 0 then ⟨max b.lo (-c), b.hi⟩
    else ⟨b.lo, min b.hi c⟩

theorem bounds_iff (r : Row) (n : Nat) (t : Int) :
    Inside (bounds r n) t ↔
    (0 ≤ t ∧ t ≤ r 0) ∧ ∀ i < n, 0 ≤ walk r t i := by
  induction n with
  | zero => simp [bounds, Inside]
  | succ n ih =>
    have step : Inside (bounds r (n+1)) t ↔
        Inside (bounds r n) t ∧ 0 ≤ walk r t n := by
      rw [bounds, alternate r t n]
      unfold Inside
      split <;> dsimp only <;> omega
    rw [step, ih]
    constructor
    · rintro ⟨⟨h, hall⟩, hn⟩
      refine ⟨h, ?_⟩
      intro i hi
      by_cases e : i = n
      · exact e.symm ▸ hn
      · exact hall i (by omega)
    · rintro ⟨h, hall⟩
      exact ⟨⟨h, fun i hi => hall i (by omega)⟩, hall n (by omega)⟩

/-- Intersect with the closing equation. lo > hi denotes an impossible board. -/
def decode (n : Nat) (r : Row) : Window :=
  let b := bounds r n
  let c := walk r 0 n
  if n % 2 = 0 then
    if c = 0 then b else ⟨1, 0⟩
  else
    if c % 2 = 0 then ⟨max b.lo (c/2), min b.hi (c/2)⟩ else ⟨1, 0⟩

theorem closing_iff (n : Nat) (r : Row) (t : Int) :
    Inside (decode n r) t ↔ Inside (bounds r n) t ∧ walk r t n = t := by
  rw [alternate]
  unfold Inside decode
  dsimp only
  split <;> split <;> (try dsimp only) <;> omega

theorem decode_iff {n : Nat} (hn : 0 < n) (r : Row) (t : Int) :
    Inside (decode n r) t ↔ Fits n r (walk r t) := by
  rw [closing_iff, bounds_iff]
  constructor
  · rintro ⟨⟨_, h⟩, hc⟩
    refine ⟨h, ?_, hc⟩
    intro i _
    rw [walk]
    omega
  · rintro ⟨h, _, hc⟩
    have h0 := h 0 hn
    have h1 : 0 ≤ walk r t 1 := by
      by_cases e : n = 1
      · subst n; rw [hc]; exact h0
      · exact h 1 (by omega)
    change 0 ≤ t at h0
    change 0 ≤ r 0 - t at h1
    exact ⟨⟨⟨h0, by omega⟩, h⟩, hc⟩

theorem exact_range {n : Nat} (hn : 0 < n) (r : Row) (t : Int) :
    Inside (decode n r) t ↔ ∃ x, Fits n r x ∧ x 0 = t := by
  rw [decode_iff hn]
  constructor
  · intro h; exact ⟨walk r t, h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [← forced hx i (by omega)]
      exact hx.1 i hi
    · intro i hi
      rw [← forced hx i (by omega), ← forced hx (i+1) (by omega)]
      exact hx.2.1 i hi
    · rw [← forced hx n (by omega)]
      exact hx.2.2

/-- Each possible first sale forces one possible value at every other stall. -/
theorem stall_iff {n : Nat} {r x y : Row} (hx : Fits n r x) (hy : Fits n r y)
    (i : Nat) (hi : i < n) : x i = y i ↔ x 0 = y 0 := by
  rw [forced hx i (by omega), forced hy i (by omega),
    alternate r (x 0) i, alternate r (y 0) i]
  split <;> omega

/-- An extra pair is either already public or pins down the entire row. -/
theorem pair_iff {n : Nat} {r x y : Row} (hx : Fits n r x) (hy : Fits n r y)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    x i + x j = y i + y j ↔ i % 2 ≠ j % 2 ∨ x 0 = y 0 := by
  rw [forced hx i (by omega), forced hy i (by omega),
    forced hx j (by omega), forced hy j (by omega),
    alternate r (x 0) i, alternate r (y 0) i,
    alternate r (x 0) j, alternate r (y 0) j]
  split <;> split <;> omega

def Unique (n : Nat) (r : Row) : Prop :=
  ∀ x y, Fits n r x → Fits n r y → ∀ i < n, x i = y i

/-- On a genuine board the two ends of the window either agree, or
    supply two indistinguishable ledgers which differ at every stall. -/
theorem unique_iff {n : Nat} {r x : Row} (hn : 0 < n) (hx : Fits n r x) :
    Unique n r ↔ (decode n r).lo = (decode n r).hi := by
  have h := (exact_range hn r (x 0)).mpr ⟨x, hx, rfl⟩
  unfold Inside at h
  constructor
  · intro hu
    have hl := (decode_iff hn r (decode n r).lo).mp (by unfold Inside; omega)
    have hr := (decode_iff hn r (decode n r).hi).mp (by unfold Inside; omega)
    exact hu _ _ hl hr 0 hn
  · intro he y z hy hz i hi
    have a := (exact_range hn r (y 0)).mpr ⟨y, hy, rfl⟩
    have b := (exact_range hn r (z 0)).mpr ⟨z, hz, rfl⟩
    unfold Inside at a b
    exact (stall_iff hy hz i hi).mpr (by omega)

theorem shifted {n : Nat} {r x : Row} (hx : Fits n r x)
    (k : Int) (i : Nat) (hi : i ≤ n) :
    walk r (x 0 + k) i = if i % 2 = 0 then x i + k else x i - k := by
  have h := forced hx i hi
  rw [alternate r (x 0) i] at h
  rw [alternate r (x 0 + k) i]
  split <;> split at h <;> omega

/-- The precise freedom left by an even ring. -/
theorem move_iff {n : Nat} {r x : Row} (hx : Fits n r x) (he : n % 2 = 0)
    (k : Int) : Fits n r (walk r (x 0 + k)) ↔
    ∀ i < n, if i % 2 = 0 then -k ≤ x i else k ≤ x i := by
  constructor
  · intro h i hi
    have a := h.1 i hi
    rw [shifted hx k i (by omega)] at a
    split <;> split at a <;> omega
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have a := h i hi
      rw [shifted hx k i (by omega)]
      split <;> split at a <;> omega
    · intro i _
      rw [walk]
      omega
    · rw [shifted hx k n (by omega), ite_eq_left he, hx.2.2]
      rfl

def HasZero (n : Nat) (x : Row) (p : Nat) : Prop :=
  ∃ i < n, i % 2 = p ∧ x i = 0

/-- A unique ledger is forced by odd length, or by a zero on each color. -/
theorem fair_iff {n : Nat} {r x : Row} (hn : 0 < n) (hx : Fits n r x) :
    Unique n r ↔ n % 2 = 1 ∨ (HasZero n x 0 ∧ HasZero n x 1) := by
  constructor
  · intro hu
    by_cases he : n % 2 = 0
    · right
      have fixed : ∀ k : Int, Fits n r (walk r (x 0 + k)) → k = 0 := by
        intro k h
        have h0 := hu _ _ hx h 0 hn
        change x 0 = x 0 + k at h0
        omega
      constructor
      · apply Classical.byContradiction
        intro h
        have : (-1 : Int) = 0 := by
          apply fixed
          apply (move_iff hx he _).mpr
          intro i hi
          have hp := hx.1 i hi
          split
          · next e =>
            have hz : x i ≠ 0 := fun a => h ⟨i, hi, e, a⟩
            omega
          · omega
        omega
      · apply Classical.byContradiction
        intro h
        have : (1 : Int) = 0 := by
          apply fixed
          apply (move_iff hx he _).mpr
          intro i hi
          have hp := hx.1 i hi
          split
          · omega
          · next e =>
            have hz : x i ≠ 0 := fun a => h ⟨i, hi, by omega, a⟩
            omega
        omega
    · left; omega
  · intro h
    have pinned : ∀ y, Fits n r y → y 0 = x 0 := by
      intro y hy
      have matchAt : ∀ i ≤ n, y i =
          if i % 2 = 0 then x i + (y 0 - x 0) else x i - (y 0 - x 0) := by
        intro i hi
        have a := shifted hx (y 0 - x 0) i hi
        rw [show x 0 + (y 0 - x 0) = y 0 by omega, ← forced hy i hi] at a
        exact a
      rcases h with ho | ⟨⟨i, hi, ei, zi⟩, ⟨j, hj, ej, zj⟩⟩
      · have a := matchAt n (by omega)
        rw [hy.2.2, hx.2.2, ite_eq_right (by omega)] at a
        omega
      · have a := matchAt i (by omega)
        have b := matchAt j (by omega)
        rw [ite_eq_left ei] at a
        rw [ite_eq_right (by omega)] at b
        have p := hy.1 i hi
        have q := hy.1 j hj
        omega
    intro y z hy hz i hi
    exact (stall_iff hy hz i hi).mpr ((pinned y hy).trans (pinned z hz).symm)

/-- Only signs with indices below the length are read. -/
def readBoard (signs : List Int) : Row := fun i => signs[i]?.getD 0

def solve (signs : List Int) : Window := decode signs.length (readBoard signs)

def ledger (signs : List Int) (t : Int) : List Int :=
  (List.range signs.length).map (walk (readBoard signs) t)

#guard solve [2, 2, 2] == ⟨1, 1⟩
#guard solve [2, 2, 2, 2, 2, 2] == ⟨0, 2⟩
#guard solve [1, 2, 1, 1, 2, 1] == ⟨0, 0⟩
#guard ledger [1, 2, 1, 1, 2, 1] 0 == [0, 1, 1, 0, 1, 1]
#guard solve [1, 1, 1] == ⟨1, 0⟩

def report (signs : List Int) (brief : Bool) : IO Unit := do
  if signs.length < 3 then
    IO.println "Give the sign totals clockwise, one integer per stall (at least three)."
    return
  let b := solve signs
  if b.lo > b.hi then
    IO.println "impossible"
  else if brief then
    IO.println s!"{b.lo} {b.hi}"
  else
    IO.println s!"{b.hi - b.lo + 1} possible ledger(s). Stall A can have {b.lo} through {b.hi}."
    IO.println s!"First: {ledger signs b.lo}"
    if b.lo < b.hi then IO.println s!"Last:  {ledger signs b.hi}"

def parse (args : List String) (brief : Bool) : IO Unit := do
  match args.mapM String.toInt? with
  | none => IO.println "Please use integers."
  | some signs => report signs brief

end PieFair

/-- Use --batch for one board per input line. The default prints example ledgers. -/
def main (args : List String) : IO Unit := do
  if args == ["--batch"] then
    let input ← IO.getStdin
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      PieFair.parse (line.trimAscii.toString.splitOn " ") true
  else PieFair.parse args false
