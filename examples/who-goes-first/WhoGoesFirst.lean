import Std

/-!
# Who Goes First?
A Lean PEACHES experiment · Christopher D. Pang with Hearthline · 22 December 2026

Read, Trained and Was are wordings. None prescribes what the answer says.
Work one scored detail at a time, allowing a response to contain many details.
The first section even allows an arbitrary answer type.

The later sections compare observations under exact resets to the same
initial state with randomness fixed. Each distinct ordered prefix may give
a different answer. This experiment posits no actual reset or model access.
-/

namespace WhoGoesFirst

/-! ## A weakest assumption needs a specified goal

A rule allows pairs (fresh answer, observed later answer). A weaker rule
allows more pairs. Unsupported observations never count as resolved. -/

abbrev Rule (α : Type) := α → α → Prop

variable {α : Type}

def Within (P Q : Rule α) := ∀ x y, P x y → Q x y

def Gives (P : Rule α) (y x : α) := P x y ∧ ∀ a, P a y → a = x

def Resolves (P : Rule α) (y : α) := ∃ x, Gives P y x

def Keeps (P : Rule α) := ∀ x, P x x

def Weakest (P : Rule α) (goal : Rule α → Prop) :=
  goal P ∧ ∀ Q, goal Q → Within Q P

/-- The largest relation that can certify a particular answer x
    when y is observed. It leaves all other columns free. -/
def exceptAt (y x : α) : Rule α := fun a b => b = y → a = x

theorem requested_answer (y x : α) :
    Weakest (exceptAt y x) (fun P => Gives P y x) := by
  constructor
  · exact ⟨fun _ => rfl, fun _ h => h rfl⟩
  · intro Q goal a b h hy
    subst b
    exact goal.2 a h

/-- Without an anchor the possible unique answers are incomparable. -/
theorem no_weakest (y : α) {a b : α} (ne : a ≠ b) :
    ¬ ∃ P, Weakest P (fun Q => Resolves Q y) := by
  rintro ⟨P, ⟨x, _, unique⟩, weak⟩
  have any (z : α) : z = x :=
    unique z (weak (exceptAt y z) ⟨z, (requested_answer y z).1⟩ z y (fun _ => rfl))
  exact ne ((any a).trans (any b).symm)

/-- Permit every unchanged answer. Now the weakest identifying rule is
    unique up to logical equivalence. It excludes exactly the changes INTO y. -/
theorem weakest_with_anchor (y : α) :
    Weakest (exceptAt y y) (fun P => Keeps P ∧ Resolves P y) := by
  constructor
  · exact ⟨fun _ h => h, y, (requested_answer y y).1⟩
  · rintro Q ⟨same, x, _, one⟩ a b possible obs
    subst b
    exact (one a possible).trans (one y (same y)).symm

/-- Given an unchanged possibility, what is necessary and sufficient
    to decode the fresh answer after this particular observation? -/
theorem resolves_iff {P : Rule α} (same : Keeps P) (y : α) :
    Resolves P y ↔ Within P (exceptAt y y) := by
  refine ⟨fun h => (weakest_with_anchor y).2 P ⟨same, h⟩, ?_⟩
  exact fun h => ⟨y, same y, fun a ha => h a y ha rfl⟩

theorem all_answers_iff {P : Rule α} (same : Keeps P) :
    (∀ y, Resolves P y) ↔ ∀ x y, P x y ↔ x = y := by
  constructor
  · intro all x y
    exact ⟨fun xy => (resolves_iff same y).mp (all y) x y xy rfl,
           fun e => e ▸ same x⟩
  · intro h y
    exact ⟨y, same y, fun a ha => (h a y).mp ha⟩

/-- Without an anchor every supported column can have its own decoder. -/
theorem all_decoders (P : Rule α) :
    (∀ y, Resolves P y) ↔ ∃ f : α → α, ∀ x y, P x y ↔ x = f y := by
  constructor
  · intro all
    let f := fun y => Classical.choose (all y)
    have good : ∀ y, Gives P y (f y) := fun y => Classical.choose_spec (all y)
    refine ⟨f, fun x y => ⟨(good y).2 x, ?_⟩⟩
    intro h
    rw [h]
    exact (good y).1
  · rintro ⟨f, eq⟩ y
    exact ⟨f y, (eq _ _).mpr rfl, fun a ha => (eq a y).mp ha⟩

/-! ## One scored feature. True means the answer includes the feature. -/

def free : Rule Bool := fun _ _ => True
def noLoss : Rule Bool := fun x y => x = true → y = true
def noGain : Rule Bool := fun x y => y = true → x = true
def stable : Rule Bool := Eq

theorem absent_iff {P : Rule Bool} (h : Keeps P) :
    Resolves P false ↔ Within P noLoss := by
  rw [resolves_iff h]
  have e : exceptAt false false = noLoss := by
    funext a b; apply propext; cases a <;> cases b <;> simp [exceptAt, noLoss]
  rw [e]

theorem present_iff {P : Rule Bool} (h : Keeps P) :
    Resolves P true ↔ Within P noGain := by
  rw [resolves_iff h]
  rfl

theorem one_way_limits : ¬ Resolves noLoss true ∧ ¬ Resolves noGain false := by
  constructor
  · intro h
    exact Bool.false_ne_true ((present_iff (P := noLoss) (fun _ e => e)).mp h
      false true (fun _ => rfl) rfl)
  · intro h
    exact Bool.false_ne_true ((absent_iff (P := noGain) (fun _ e => e)).mp h
      true false (fun _ => rfl) rfl)

/-! ## Six orders, fifteen nonempty prefixes

Each run contains the three wordings exactly once. Under that contract,
the first two words uniquely specify the order, so it is safe to key
the second answer by order. The third answer has its own cell. -/

inductive Word where | read | trained | was
deriving DecidableEq, Repr
inductive Order where | RTW | RWT | TRW | TWR | WRT | WTR
deriving DecidableEq, Repr

open Word Order

def first : Order → Word
  | RTW | RWT => read
  | TRW | TWR => trained
  | WRT | WTR => was

def second : Order → Word
  | TRW | WRT => read
  | RTW | WTR => trained
  | RWT | TWR => was

def last : Order → Word
  | TWR | WTR => read
  | RWT | WRT => trained
  | RTW | TRW => was

def swap : Order → Order
  | RTW => TRW
  | TRW => RTW
  | RWT => WRT
  | WRT => RWT
  | TWR => WTR
  | WTR => TWR

theorem swap_laws (o : Order) :
    swap (swap o) = o ∧ swap o ≠ o ∧ first (swap o) = second o ∧
    second (swap o) = first o ∧ last (swap o) = last o := by
  cases o <;> decide

theorem order_covers (o : Order) (w : Word) :
    w = first o ∨ w = second o ∨ w = last o := by
  cases o <;> cases w <;> decide

theorem prefix_key (a b : Order) :
    first a = first b → second a = second b → a = b := by
  cases a <;> cases b <;> decide

structure World where
  fresh : Word → Bool
  next : Order → Bool
  final : Order → Bool

structure Row where
  a : Bool
  b : Bool
  c : Bool
deriving DecidableEq, Repr

def see (h : World) (o : Order) : Row := ⟨h.fresh (first o), h.next o, h.final o⟩

/-- Each comparison is with that same wording asked first.
    There is no monotonicity assumption between two different wordings. -/
def Obeys (P : Rule Bool) (h : World) :=
  ∀ o, P (h.fresh (second o)) (h.next o) ∧ P (h.fresh (last o)) (h.final o)

def flat (f : Word → Bool) : World :=
  ⟨f, fun o => f (second o), fun o => f (last o)⟩

theorem flat_obeys {P : Rule Bool} (h : Keeps P) (f : Word → Bool) :
    Obeys P (flat f) := fun _ => ⟨h _, h _⟩

/-- This matches the lone scored Was response. All four assignments
    to the other two fresh tags survive even under full stability. -/
theorem was_only (r t : Bool) :
    ∃ h, Obeys stable h ∧ h.fresh was = true ∧ h.fresh read = r ∧
      h.fresh trained = t := by
  let f : Word → Bool := fun w => match w with
    | Word.read => r
    | trained => t
    | was => true
  exact ⟨flat f, flat_obeys (P := stable) (fun _ => rfl) f, rfl, rfl, rfl⟩

/-- Any one complete run admits a stable explanation. -/
theorem stable_for_any_run (o : Order) (r : Row) :
    ∃ h, Obeys stable h ∧ see h o = r := by
  let f : Word → Bool := fun w =>
    if w = first o then r.a else if w = second o then r.b else r.c
  refine ⟨flat f, flat_obeys (P := stable) (fun _ => rfl) f, ?_⟩
  cases o <;> rfl

/-- Exact identification region after any one full run, in any order.
    Unmeasured cells can be filled with the corresponding fresh values. -/
theorem one_run_iff {P : Rule Bool} (keep : Keeps P) (o : Order) (r : Row)
    (f : Word → Bool) :
    (∃ h, Obeys P h ∧ see h o = r ∧ h.fresh = f) ↔
    f (first o) = r.a ∧ P (f (second o)) r.b ∧ P (f (last o)) r.c := by
  constructor
  · rintro ⟨h, good, rfl, rfl⟩
    exact ⟨rfl, good o⟩
  · rintro ⟨a, b, c⟩
    let h : World :=
      ⟨f, fun i => if i = o then r.b else f (second i),
          fun i => if i = o then r.c else f (last i)⟩
    refine ⟨h, ?_, ?_, rfl⟩
    · intro i
      by_cases e : i = o
      · subst i; simpa [h] using And.intro b c
      · simp only [h, if_neg e]; exact ⟨keep _, keep _⟩
    · simp [h, see, a]

/-! ## Which sets of runs can settle a question?

A plan selects complete three-word runs, each starting from the same
initial state. Determination means agreement in all compatible worlds.
A lower bound can therefore be proved by constructing two such worlds. -/

abbrev Plan := Order → Prop
def Agree (S : Plan) (h k : World) :=
  ∀ o, S o → see h o = see k o

def Determines {β : Sort _} (P : Rule Bool) (S : Plan) (target : World → β) :=
  ∀ h k, Obeys P h → Obeys P k → Agree S h k → target h = target k

def Starts (S : Plan) := ∀ w, ∃ o, S o ∧ first o = w

def NoSwap (h : World) := ∀ o, h.final o = h.final (swap o)
def SinglesNeutral (h : World) := ∀ o, h.next o = h.fresh (second o)

/-- A common possible later value makes it possible to hide a fresh value.
    This hypothesis holds for the free rule and each one-sided rule. -/
def CommonLater (P : Rule Bool) := ∃ b, ∀ a, P a b
def CommonFresh (P : Rule Bool) := ∃ a, ∀ b, P a b

theorem main_rules :
    (CommonLater free ∧ CommonFresh free) ∧
    (CommonLater noLoss ∧ CommonFresh noLoss) ∧
    (CommonLater noGain ∧ CommonFresh noGain) := by
  exact ⟨⟨⟨true, fun _ => trivial⟩, ⟨true, fun _ => trivial⟩⟩,
    ⟨⟨true, fun _ _ => rfl⟩, ⟨false, fun _ h => (Bool.false_ne_true h).elim⟩⟩,
    ⟨⟨false, fun _ h => (Bool.false_ne_true h).elim⟩, ⟨true, fun _ _ => rfl⟩⟩⟩

theorem fresh_at_iff {P : Rule Bool} (hide : CommonLater P) (S : Plan) (w : Word) :
    Determines P S (fun h => h.fresh w) ↔ ∃ o, S o ∧ first o = w := by
  constructor
  · intro exactRead
    obtain ⟨b, ok⟩ := hide
    let left : World := ⟨fun _ => false, fun _ => b, fun _ => b⟩
    let right : World := ⟨fun z => decide (z = w), fun _ => b, fun _ => b⟩
    apply Classical.byContradiction
    intro missing
    have eq : Agree S left right := by
      intro o ho
      have ne : first o ≠ w := fun e => missing ⟨o, ho, e⟩
      simp [see, left, right, ne]
    have result := exactRead left right (fun _ => ⟨ok _, ok _⟩)
      (fun _ => ⟨ok _, ok _⟩) eq
    simp [left, right] at result
  · rintro ⟨o, asked, rfl⟩ h k _ _ agree
    exact congrArg Row.a (agree o asked)

theorem fresh_plan_iff {P : Rule Bool} (hide : CommonLater P) (S : Plan) :
    Determines P S World.fresh ↔ Starts S := by
  constructor
  · intro all w
    exact (fresh_at_iff hide S w).mp fun h k a b eq =>
      congrFun (all h k a b eq) w
  · intro haveAll h k a b eq
    funext w
    exact (fresh_at_iff hide S w).mpr (haveAll w) h k a b eq

/-- Stability changes the needed experimental design, but it cannot
    transfer one wording's answer to another, as was_only shows. -/
theorem stable_plan_iff (S : Plan) :
    Determines stable S World.fresh ↔ ∃ o, S o := by
  constructor
  · intro det
    apply Classical.byContradiction
    intro empty
    have h := det (flat (fun _ => true)) (flat (fun _ => false))
      (flat_obeys (P := stable) (fun _ => rfl) _) (flat_obeys (P := stable) (fun _ => rfl) _)
      (fun o a => (empty ⟨o, a⟩).elim)
    exact Bool.false_ne_true (congrFun h.symm was)
  · rintro ⟨o, asked⟩ h k a b same
    funext w
    rcases order_covers o w with e | e | e
    · rw [e]; exact congrArg Row.a (same o asked)
    · rw [e]; exact Eq.trans (a o).1 ((congrArg Row.b (same o asked)).trans (Eq.symm (b o).1))
    · rw [e]; exact Eq.trans (a o).2 ((congrArg Row.c (same o asked)).trans (Eq.symm (b o).2))

/-- Only one order has a different last response. All one-word primers
    still have zero effect. -/
def pulse (b : Bool) (o : Order) : World :=
  ⟨fun _ => b, fun _ => b, fun i => if i = o then !b else b⟩

theorem pure_order (b : Bool) (o : Order) :
    SinglesNeutral (pulse b o) ∧ (pulse b o).final o ≠ (pulse b o).final (swap o) ∧
    ∀ i, i ≠ o → see (pulse b o) i = see (flat (fun _ => b)) i := by
  have ne := (swap_laws o).2.1
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · cases b <;> simp [pulse, ne]
  · intro i hi; simp [see, pulse, flat, hi]

theorem example_read_last :
    let h := pulse false WTR
    Obeys noLoss h ∧ SinglesNeutral h ∧ h.fresh Word.read = false ∧
      h.final WTR = true ∧ h.final TWR = false := by
  exact ⟨fun _ => ⟨fun h => (Bool.false_ne_true h).elim,
    fun h => (Bool.false_ne_true h).elim⟩, fun _ => rfl, rfl, rfl, rfl⟩

theorem full_table {S : Plan} (all : ∀ o, S o) {h k : World} (eq : Agree S h k) :
    h = k := by
  have fresh : h.fresh = k.fresh := by
    funext w
    cases w with
    | read => exact congrArg Row.a (eq RTW (all _))
    | trained => exact congrArg Row.a (eq TRW (all _))
    | was => exact congrArg Row.a (eq WRT (all _))
  have nxt : h.next = k.next := funext fun i => congrArg Row.b (eq i (all _))
  have fin : h.final = k.final := funext fun i => congrArg Row.c (eq i (all _))
  cases h; cases k
  simp_all

/-- On a constant transcript a universally correct reader cannot stop
    while any order is missing. This concerns the information in a transcript,
    regardless of how the reader chose it. -/
theorem only_full {P : Rule Bool} (flex : CommonFresh P) (S : Plan)
    (test : World → Prop) (constant : ∀ b, test (flat (fun _ => b)))
    (flip : ∀ b o, ¬ test (pulse b o)) :
    Determines P S test ↔ ∀ o, S o := by
  constructor
  · intro determines o
    apply Classical.byContradiction
    intro missed
    obtain ⟨b, ok⟩ := flex
    have eq : Agree S (pulse b o) (flat (fun _ => b)) := by
      intro i hi
      exact (pure_order b o).2.2 i (fun e => missed (e ▸ hi))
    have same := determines _ _ (fun _ => ⟨ok _, ok _⟩)
      (fun _ => ⟨ok _, ok _⟩) eq
    exact flip b o (same.symm ▸ constant b)
  · intro all h k _ _ eq
    exact congrArg test (full_table all eq)

theorem swaps_iff {P : Rule Bool} (flex : CommonFresh P) (S : Plan) :
    Determines P S NoSwap ↔ ∀ o, S o :=
  only_full flex S NoSwap (fun _ _ => rfl)
    (fun b o h => (pure_order b o).2.1 (h o))

theorem stability_iff {P : Rule Bool} (flex : CommonFresh P) (S : Plan) :
    Determines P S (Obeys stable) ↔ ∀ o, S o := by
  apply only_full flex S _ (fun _ _ => ⟨rfl, rfl⟩)
  intro b o h
  have bad := (h o).2
  cases b <;> simp [stable, pulse] at bad

/-- With stability assumed, both invariance questions are settled for free. -/
theorem stable_answers (S : Plan) :
    Determines stable S NoSwap ∧ Determines stable S (Obeys stable) := by
  have same : ∀ h, Obeys stable h → NoSwap h := by
    intro h stableH o
    have e := (swap_laws o).2.2.2.2
    exact Eq.trans (Eq.symm (stableH o).2)
      ((congrArg h.fresh e.symm).trans (stableH (swap o)).2)
  exact ⟨fun h k a b _ => propext ⟨fun _ => same k b, fun _ => same h a⟩,
    fun _ _ a b _ => propext ⟨fun _ => b, fun _ => a⟩⟩

end WhoGoesFirst

/-! ## A transparent overlay

Fix the rubric before comparing answers. A profile says which items the
answer contains. The counts are over rubric slots, so a repeated item is
counted twice. Distinct items (Nodup) are needed for the gap-free range.
The profiles can represent read, trained on and was in any order.
-/
namespace WhoGoesFirst.Layers

variable {α : Type}

abbrev Profile (α : Type) := α → Bool

def Keeps (r : List α) (a b : Profile α) : Prop :=
  ∀ i ∈ r, a i = true → b i = true

noncomputable def size : List α → Profile α → Nat
  | [], _ => 0
  | i :: r, p => (p i).toNat + size r p

noncomputable def added (r : List α) (a b : Profile α) := size r fun i => !a i && b i
noncomputable def dropped (r : List α) (a b : Profile α) := added r b a
noncomputable def flicker (r : List α) (a b c : Profile α) :=
  size r fun i => (a i == c i) && (a i != b i)

theorem size_zero (r : List α) (a : Profile α) :
    size r a = 0 ↔ ∀ i ∈ r, a i = false := by
  induction r with
  | nil => simp [size]
  | cons i r ih =>
    simp only [size, Nat.add_eq_zero, ih, List.forall_mem_cons]
    cases a i <;> simp

theorem no_drops (r : List α) (a b : Profile α) :
    dropped r a b = 0 ↔ Keeps r a b := by
  unfold dropped added Keeps
  rw [size_zero]
  exact forall_congr' fun i => forall_congr' fun _ => by
    cases a i <;> cases b i <;> decide

theorem balance (r : List α) (a b : Profile α) :
    added r a b + size r a = size r b + dropped r a b := by
  unfold dropped added
  induction r with
  | nil => rfl
  | cons i r ih =>
    simp only [size]
    have rule : ∀ x y : Bool, (!x && y).toNat + x.toNat =
        y.toNat + (!y && x).toNat := by decide
    have := rule (a i) (b i)
    omega

/-- For net growth n, exactly n items were added iff the overlay lost nothing. -/
theorem net_growth {r : List α} {a b : Profile α} {n : Nat}
    (net : size r b = size r a + n) :
    added r a b = n ↔ dropped r a b = 0 := by
  have := balance r a b
  omega

theorem overlay_iff {r : List α} {a b : Profile α} {n : Nat}
    (net : size r b = size r a + n) :
    added r a b = n ↔ Keeps r a b :=
  (net_growth net).trans (no_drops r a b)

/-- The intermediate answer can add an item and lose it again (010)
    or lose an item and restore it (101). Each contributes one extra gain. -/
theorem through_middle (r : List α) (a b c : Profile α) :
    added r a b + added r b c = added r a c + flicker r a b c := by
  unfold added flicker
  induction r with
  | nil => rfl
  | cons i r ih =>
    simp only [size]
    have rule : ∀ x y z : Bool, (!x && y).toNat + (!y && z).toNat =
        (!x && z).toNat + ((x == z) && (x != y)).toNat := by decide
    have := rule (a i) (b i) (c i)
    omega

theorem exact_chain {r : List α} {a b c : Profile α} (ends : Keeps r a c) :
    added r a b + added r b c = added r a c ↔ Keeps r a b ∧ Keeps r b c := by
  rw [through_middle, Nat.add_eq_left]
  unfold flicker
  rw [size_zero]
  have rule : ∀ x y z : Bool, (x = true → z = true) →
      (((x == z) && (x != y)) = false ↔
      (x = true → y = true) ∧ (y = true → z = true)) := by decide
  constructor
  · intro h
    have both := fun i hi => (rule (a i) (b i) (c i) (ends i hi)).mp (h i hi)
    exact ⟨fun i hi => (both i hi).1, fun i hi => (both i hi).2⟩
  · rintro ⟨ab, bc⟩ i hi
    exact (rule _ _ _ (ends i hi)).mpr ⟨ab i hi, bc i hi⟩

theorem keeps_refl (r : List α) (a : Profile α) : Keeps r a a :=
  fun _ _ => id

theorem added_bound {r : List α} {k a c : Profile α}
    (ka : Keeps r k a) (ac : Keeps r a c) : added r a c ≤ added r k c := by
  have kc : Keeps r k c := fun i hi h => ac i hi (ka i hi h)
  have := (exact_chain (b := a) kc).mpr ⟨ka, ac⟩
  omega

theorem endpoints {r : List α} {k c : Profile α} (kc : Keeps r k c) :
    (∃ a, Keeps r k a ∧ Keeps r a c ∧ added r a c = 0) ∧
    (∃ a, Keeps r k a ∧ Keeps r a c ∧ added r a c = added r k c) :=
  ⟨⟨c, kc, keeps_refl r c, (no_drops r c c).mpr (keeps_refl r c)⟩,
   ⟨k, keeps_refl r k, kc, rfl⟩⟩

private theorem size_congr {r : List α} {a b : Profile α}
    (same : ∀ i ∈ r, a i = b i) : size r a = size r b := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [size, size, same i (by simp), ih (fun j hj => same j (by simp [hj]))]

/-- If the fresh answer lies between a known core k and an observed overlay c,
    every number of additions in the interval is possible on a distinct rubric. -/
theorem exact_range {r : List α} {k c : Profile α}
    (distinct : r.Nodup) (kc : Keeps r k c) (n : Nat) :
    (∃ a, Keeps r k a ∧ Keeps r a c ∧ added r a c = n) ↔ n ≤ added r k c := by
  classical
  constructor
  · rintro ⟨a, ka, ac, rfl⟩
    exact added_bound ka ac
  · intro bound
    induction r generalizing n with
    | nil =>
      exact ⟨k, keeps_refl _ _, kc, (Nat.eq_zero_of_le_zero bound).symm⟩
    | cons i r ih =>
      obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
      let cap := added r k c
      obtain ⟨a, ka, ac, count⟩ := ih rest (fun j hj => kc j (by simp [hj]))
        (min n cap) (Nat.min_le_right _ _)
      let x := if n ≤ cap then c i else k i
      let b := fun j => if j = i then x else a j
      have head : b i = x := by simp [b]
      have tail (j) (hj : j ∈ r) : b j = a j := by
        have ne : j ≠ i := fun h => fresh (h ▸ hj)
        simp [b, ne]
      refine ⟨b, ?_, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | h
        · rw [head]; unfold x; split
          · exact kc _ (by simp)
          · exact id
        · rw [tail _ h]; exact ka _ h
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | h
        · rw [head]; unfold x; split
          · exact id
          · exact kc _ (by simp)
        · rw [tail _ h]; exact ac _ h
      · have agree : added r b c = added r a c :=
          size_congr (fun j h => by simp only [tail j h])
        change (!b i && c i).toNat + added r b c = n
        rw [head, agree, count]
        change n ≤ (!k i && c i).toNat + cap at bound
        unfold x
        split
        · have z : ∀ t : Bool, (!t && t).toNat = 0 := by decide
          rw [z]
          omega
        · have unit : ∀ t : Bool, t.toNat ≤ 1 := by decide
          have := unit (!k i && c i)
          omega

/-- A stronger form for partial knowledge. lo lists the items known to be
    present in the fresh baseline. hi lists those still possible. The output
    c is held fixed. Every intermediate baseline is allowed. -/
theorem interval {r : List α} {lo hi c : Profile α}
    (distinct : r.Nodup) (lh : Keeps r lo hi) (hc : Keeps r hi c) (n : Nat) :
    (∃ a, Keeps r lo a ∧ Keeps r a hi ∧ added r a c = n) ↔
      added r hi c ≤ n ∧ n ≤ added r lo c := by
  have lc : Keeps r lo c := fun i hi' h => hc i hi' (lh i hi' h)
  have total := (exact_chain (b := hi) lc).mpr ⟨lh, hc⟩
  constructor
  · rintro ⟨a, la, ah, rfl⟩
    have ac : Keeps r a c := fun i hi' h => hc i hi' (ah i hi' h)
    exact ⟨added_bound ah hc, added_bound la ac⟩
  · rintro ⟨left, right⟩
    obtain ⟨a, la, ah, count⟩ := (exact_range distinct lh
      (n - added r hi c)).mpr (by omega)
    have ac : Keeps r a c := fun i hi' h => hc i hi' (ah i hi' h)
    have sum := (exact_chain (b := hi) ac).mpr ⟨ah, hc⟩
    exact ⟨a, la, ah, by omega⟩

/-- In this interval model a unique count requires every optional item
    to be settled. Correlated alternatives outside this model can differ. -/
theorem count_known_iff {r : List α} {lo hi c : Profile α}
    (distinct : r.Nodup) (lh : Keeps r lo hi) (hc : Keeps r hi c) :
    (∀ a b, Keeps r lo a → Keeps r a hi → Keeps r lo b → Keeps r b hi →
      added r a c = added r b c) ↔ ∀ i ∈ r, lo i = hi i := by
  have lc : Keeps r lo c := fun i hi' h => hc i hi' (lh i hi' h)
  have total := (exact_chain (b := hi) lc).mpr ⟨lh, hc⟩
  constructor
  · intro same i hi'
    have equal := same lo hi (keeps_refl _ _) lh lh (keeps_refl _ _)
    have hl := (no_drops r hi lo).mp (by unfold dropped; omega)
    exact Bool.eq_iff_iff.mpr ⟨lh i hi', hl i hi'⟩
  · intro equal a b la ah lb bh
    have zero := (no_drops r hi lo).mpr (fun i hi' => (equal i hi').symm ▸ id)
    unfold dropped at zero
    have ea := (interval distinct lh hc _).mp ⟨a, la, ah, rfl⟩
    have eb := (interval distinct lh hc _).mp ⟨b, lb, bh, rfl⟩
    omega

end WhoGoesFirst.Layers

namespace WhoGoesFirst.Layers

variable {α : Type}

/-- W was seen first, D is a later Read. The fresh Read A contains the
    known core K, and W preserves A. If context can only add to Read,
    exactly the W features missing in D are forced additions.
    All remaining counts up to the core bound can still be attained. -/
theorem late_can_only_add {r : List α} {k w d : Profile α}
    (distinct : r.Nodup) (kw : Keeps r k w) (kd : Keeps r k d) (n : Nat) :
    (∃ a, Keeps r k a ∧ Keeps r a w ∧ Keeps r a d ∧ added r a w = n) ↔
      added r d w ≤ n ∧ n ≤ added r k w := by
  let upper : Profile α := fun i => w i && d i
  have ku : Keeps r k upper :=
    fun i hi h => Bool.and_eq_true_iff.mpr ⟨kw i hi h, kd i hi h⟩
  have uw : Keeps r upper w :=
    fun _ _ h => (Bool.and_eq_true_iff.mp h).1
  have eq : added r upper w = added r d w := by
    apply size_congr
    intro i _
    unfold upper
    cases w i <;> cases d i <;> rfl
  rw [← eq, ← interval distinct ku uw]
  constructor
  · rintro ⟨a, ka, aw, ad, count⟩
    exact ⟨a, ka, fun i hi h => Bool.and_eq_true_iff.mpr ⟨aw i hi h, ad i hi h⟩, count⟩
  · rintro ⟨a, ka, au, count⟩
    exact ⟨a, ka, fun i hi h => (Bool.and_eq_true_iff.mp (au i hi h)).1,
      fun i hi h => (Bool.and_eq_true_iff.mp (au i hi h)).2, count⟩

/-- In the reverse regime context can only remove from Read.
    Every feature seen in D must already be in A. The core and D
    together set the sharp upper bound, and zero remains possible. -/
theorem late_can_only_remove {r : List α} {k w d : Profile α}
    (distinct : r.Nodup) (kw : Keeps r k w) (dw : Keeps r d w) (n : Nat) :
    (∃ a, Keeps r k a ∧ Keeps r a w ∧ Keeps r d a ∧ added r a w = n) ↔
      n ≤ added r (fun i => k i || d i) w := by
  let lower : Profile α := fun i => k i || d i
  have lw : Keeps r lower w := fun i hi h =>
    (Bool.or_eq_true_iff.mp h).elim (kw i hi) (dw i hi)
  rw [← exact_range distinct lw]
  constructor
  · rintro ⟨a, ka, aw, da, count⟩
    exact ⟨a, fun i hi h => (Bool.or_eq_true_iff.mp h).elim (ka i hi) (da i hi), aw, count⟩
  · rintro ⟨a, la, aw, count⟩
    exact ⟨a, fun i hi h => la i hi (Bool.or_eq_true_iff.mpr (.inl h)), aw,
      fun i hi h => la i hi (Bool.or_eq_true_iff.mpr (.inr h)), count⟩

end WhoGoesFirst.Layers
