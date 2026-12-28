import Std

/-!
# Chain or Cut
A Lean PEACHES experiment · Christopher D. Pang with Hearthline · 22 December 2026

Was a specified contribution from a particular source actually carried
into the result? The predicate is relative to that source. Similarity,
opportunity, motive and wrongdoing are separate questions.

1. Any admissible histories and receipts, including multiple reports per history.
2. Arbitrary directed provenance graphs. Two attainable bounds suffice.
3. The exact fixed monitoring rule for any collection of two-link routes.
4. An executable four-link model, the limits of the bounds, minimal certificates,
   and exact adaptive query complexity for every partial record.

Lean 4.24.0 with Std. See README.md for meanings, assumptions and examples.
-/

namespace ChainOrCut

/-! ## 1. What could a reader of receipts possibly recover? -/

section Information
variable {H P R : Type}

/-- A report can arrive alongside an already visible public record.
    An issuer need not be deterministic. Only admitted pairs are scored. -/
def Exact (depends : H → Prop) (view : H → P) (mayIssue : H → R → Prop) : Prop :=
  ∃ read : P → R → Bool, ∀ h r, mayIssue h r →
    (read (view h) r = true ↔ depends h)

/-- The receipt has to separate opposite histories within each public record. -/
def Separates (depends : H → Prop) (view : H → P) (mayIssue : H → R → Prop) : Prop :=
  ∀ x y, view x = view y → depends x → ¬ depends y →
    ∀ r, mayIssue x r → ¬ mayIssue y r

/-- The general necessary AND sufficient condition. This is existence,
    not a promise of an efficient or computable reader on arbitrary types. -/
theorem exact_iff (depends : H → Prop) (view : H → P) (mayIssue : H → R → Prop) :
    Exact depends view mayIssue ↔ Separates depends view mayIssue := by
  classical
  constructor
  · rintro ⟨read, correct⟩ x y same yes no r hx hy
    have t := (correct x r hx).mpr yes
    rw [same] at t
    exact no ((correct y r hy).mp t)
  · intro sep
    refine ⟨fun p r => decide (∃ x, view x = p ∧ mayIssue x r ∧ depends x), ?_⟩
    intro y r hy
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨x, eq, hx, yes⟩
      exact Classical.byContradiction fun no => sep x y eq yes no r hx hy
    · exact fun yes => ⟨y, rfl, hy, yes⟩

/-- When a bit is reliably obtained from the full history, it suffices.
    This is a message bound. Obtaining or justifying it is a different task. -/
theorem trusted_bit (depends : H → Prop) (view : H → P) :
    ∃ stamp : H → Bool, Exact depends view (fun h r => stamp h = r) := by
  classical
  refine ⟨fun h => decide (depends h), fun _ r => r, ?_⟩
  intro h r issued
  subst r
  exact decide_eq_true_iff

/-- Any processing of the same insufficient log still collides. -/
theorem same_log {L : Type} {depends : H → Prop} {view : H → P} {log : H → L}
    {x y : H} (publicEq : view x = view y) (logEq : log x = log y)
    (yes : depends x) (no : ¬ depends y) (stamp : L → R) :
    ¬ Exact depends view (fun h r => stamp (log h) = r) := by
  intro good
  exact (exact_iff ..).mp good x y publicEq yes no _ rfl (congrArg stamp logEq.symm)

/-- If the same report can be issued in both worlds, even a large
    message alphabet cannot help. A free self-declaration is one example. -/
theorem common_report {depends : H → Prop} {view : H → P} {issue : H → R → Prop}
    {x y : H} {r : R} (eq : view x = view y) (yes : depends x) (no : ¬ depends y)
    (hx : issue x r) (hy : issue y r) : ¬ Exact depends view issue :=
  fun good => (exact_iff ..).mp good x y eq yes no r hx hy

end Information

/-! ## 2. A provenance graph of actual contributions, not access permissions -/

abbrev Graph (V : Type) := V → V → Prop

variable {V : Type}

def Sub (g h : Graph V) : Prop := ∀ ⦃a b⦄, g a b → h a b

/-- Finite directed paths, including a zero-length path to oneself. -/
inductive Reach (g : Graph V) (s : V) : V → Prop where
  | here : Reach g s s
  | step {u v} : Reach g s u → g u v → Reach g s v

/-- A partition with no outgoing edge from the source side. -/
def Cut (g : Graph V) (s t : V) : Prop :=
  ∃ left : V → Prop, left s ∧ ¬ left t ∧ ∀ ⦃u v⦄, left u → g u v → left v

theorem Reach.mono {g h : Graph V} {s t : V} (p : Reach g s t) (le : Sub g h) :
    Reach h s t := by
  induction p with
  | here => exact .here
  | step _ e ih => exact .step ih (le e)

theorem cut_iff {g : Graph V} {s t : V} : Cut g s t ↔ ¬ Reach g s t := by
  constructor
  · rintro ⟨left, start, stop, closed⟩ path
    apply stop
    clear stop
    induction path with
    | here => exact start
    | step _ e ih => exact closed ih e
  · exact fun no => ⟨Reach g s, .here, no, fun _ _ p e => .step p e⟩

/-- The two bounds must each be possible as a whole. Intermediate
    graphs may be missing. The assumption forces a nonempty family. -/
structure Envelope (fits : Graph V → Prop) (lo hi : Graph V) : Prop where
  lower : fits lo
  upper : fits hi
  bounds : ∀ g, fits g → Sub lo g ∧ Sub g hi

section Bounds
variable {fits : Graph V → Prop} {lo hi : Graph V} {s t : V}

/-- Even without attainable bounds, certificates are sound. -/
theorem chain_sound (bounded : ∀ g, fits g → Sub lo g) (p : Reach lo s t) :
    ∀ g, fits g → Reach g s t :=
  fun g h => p.mono (bounded g h)

theorem cut_sound (bounded : ∀ g, fits g → Sub g hi) (c : Cut hi s t) :
    ∀ g, fits g → ¬ Reach g s t :=
  fun g h p => cut_iff.mp c (p.mono (bounded g h))

theorem dependent_iff (e : Envelope fits lo hi) :
    (∀ g, fits g → Reach g s t) ↔ Reach lo s t :=
  ⟨fun all => all lo e.lower, chain_sound (fun g h => (e.bounds g h).1)⟩

theorem independent_iff (e : Envelope fits lo hi) :
    (∀ g, fits g → ¬ Reach g s t) ↔ Cut hi s t :=
  ⟨fun all => cut_iff.mpr (all hi e.upper), cut_sound (fun g h => (e.bounds g h).2)⟩

/-- The two extreme histories themselves witness every open case. -/
theorem open_iff (e : Envelope fits lo hi) :
    ((∃ g, fits g ∧ Reach g s t) ∧ (∃ g, fits g ∧ ¬ Reach g s t)) ↔
      ¬ Reach lo s t ∧ Reach hi s t := by
  constructor
  · rintro ⟨⟨g, hg, yes⟩, ⟨k, hk, no⟩⟩
    exact ⟨fun p => no (p.mono (e.bounds k hk).1), yes.mono (e.bounds g hg).2⟩
  · rintro ⟨no, yes⟩
    exact ⟨⟨hi, e.upper, yes⟩, ⟨lo, e.lower, no⟩⟩

theorem chain_or_cut (e : Envelope fits lo hi) :
    (∃ answer : Bool, ∀ g, fits g → (answer = true ↔ Reach g s t)) ↔
      Reach lo s t ∨ Cut hi s t := by
  constructor
  · rintro ⟨b, correct⟩
    cases b with
    | false =>
      exact .inr ((independent_iff e).mp fun g hg p => Bool.false_ne_true ((correct g hg).mpr p))
    | true => exact .inl ((dependent_iff e).mp fun g hg => (correct g hg).mp rfl)
  · rintro (p | c)
    · exact ⟨true, fun g h => ⟨fun _ => (dependent_iff e).mpr p g h, fun _ => rfl⟩⟩
    · exact ⟨false, fun g h => ⟨fun f => (Bool.false_ne_true f).elim,
        fun path => ((independent_iff e).mpr c g h path).elim⟩⟩

end Bounds

/-! ## 3. Any number of two-link routes

A fixed plan must cover every link if every assignment is admissible.
A certificate for one observed world can be far smaller. -/
namespace Routes

variable {I : Type u}

abbrev World (I : Type u) := I × Bool → Bool

def Used (w : World I) : Prop :=
  ∃ i, w (i, false) = true ∧ w (i, true) = true

/-- The links in M have been read and agree. All other links are free. -/
def Matches (M : I × Bool → Prop) (w v : World I) : Prop :=
  ∀ e, M e → w e = v e

theorem forces_use_iff (M : I × Bool → Prop) (w : World I) :
    (∀ v, Matches M w v → Used v) ↔
    ∃ i, (M (i, false) ∧ w (i, false) = true) ∧
         (M (i, true) ∧ w (i, true) = true) := by
  classical
  constructor
  · intro h
    let lo : World I := fun e => if M e then w e else false
    have agrees : Matches M w lo := fun e he => by simp [lo, he]
    obtain ⟨i, a, b⟩ := h lo agrees
    exact ⟨i, by simpa [lo] using a, by simpa [lo] using b⟩
  · rintro ⟨i, ⟨ma, a⟩, ⟨mb, b⟩⟩ v hv
    exact ⟨i, (hv _ ma).symm.trans a, (hv _ mb).symm.trans b⟩

theorem forces_nonuse_iff (M : I × Bool → Prop) (w : World I) :
    (∀ v, Matches M w v → ¬ Used v) ↔
    ∀ i, (M (i, false) ∧ w (i, false) = false) ∨
         (M (i, true) ∧ w (i, true) = false) := by
  classical
  constructor
  · intro h i
    let hi : World I := fun e => if M e then w e else true
    have agrees : Matches M w hi := fun e he => by simp [hi, he]
    have blocked (e) : hi e ≠ true → M e ∧ w e = false := by
      by_cases he : M e <;> simp [hi, he]
    by_cases ha : hi (i, false) = true
    · exact .inr (blocked _ fun hb => h hi agrees ⟨i, ha, hb⟩)
    · exact .inl (blocked _ ha)
  · rintro h v hv ⟨i, a, b⟩
    rcases h i with ⟨ma, ha⟩ | ⟨mb, hb⟩
    · exact Bool.false_ne_true (ha.symm.trans ((hv _ ma).trans a))
    · exact Bool.false_ne_true (hb.symm.trans ((hv _ mb).trans b))

/-- Every link is pivotal. Change it alone on the only live route. -/
theorem pivotal (e : I × Bool) :
    ∃ w v : World I, Used w ∧ ¬ Used v ∧ ∀ f, f ≠ e → w f = v f := by
  classical
  obtain ⟨i, side⟩ := e
  let w : World I := fun f => decide (f.1 = i)
  let v : World I := fun f => if f = (i, side) then false else w f
  refine ⟨w, v, ⟨i, by simp [w], by simp [w]⟩, ?_, fun f hf => by simp [v, hf]⟩
  rintro ⟨j, a, b⟩
  by_cases h : j = i
  · subst j
    cases side <;> simp [v] at a b
  · simp [v, w, h] at a

/-- A fixed monitoring plan that must always decide needs every link. -/
theorem fixed_monitor_iff (M : I × Bool → Prop) :
    (∀ w v, Matches M w v → (Used w ↔ Used v)) ↔ ∀ e, M e := by
  constructor
  · intro decides e
    apply Classical.byContradiction
    intro missed
    obtain ⟨w, v, yes, no, same⟩ := pivotal e
    have agrees : Matches M w v :=
      fun f hf => same f (fun eq => missed (eq ▸ hf))
    exact no ((decides w v agrees).mp yes)
  · intro all w v agrees
    have eq : w = v := funext fun e => agrees e (all e)
    rw [eq]

end Routes

/-! ## 4. Two possible routes to the same result

S is a specific source artifact. R represents review, T a trained model,
and O the output. Link order is SR, RO, ST, TO. R and T have ports for the
contribution in question. Either port can also be filled independently.
Connecting an output to such a port alone does not show that S supplied it.
-/

namespace Diamond

structure Four (α : Type) where
  sr : α
  ro : α
  st : α
  toOut : α
deriving DecidableEq, Repr

abbrev History := Four Bool

def used (w : History) : Bool := (w.sr && w.ro) || (w.st && w.toOut)

inductive Node where | source | review | training | output
open Node

def graph (w : History) : Graph Node
  | source, review => w.sr = true
  | review, output => w.ro = true
  | source, training => w.st = true
  | training, output => w.toOut = true
  | _, _ => False

def seen (w : History) : Node → Prop
  | source => True
  | review => w.sr = true
  | training => w.st = true
  | output => used w = true

/-- Bridge from the executable Boolean to actual graph reachability. -/
theorem reach_iff (w : History) :
    Reach (graph w) source output ↔ used w = true := by
  constructor
  · have inv : ∀ v, Reach (graph w) source v → seen w v := by
      intro v path
      induction path with
      | here => trivial
      | @step u v _ e ih =>
        cases u <;> cases v <;> simp [seen, graph, used] at * <;> grind
    exact inv output
  · simp only [used, Bool.or_eq_true, Bool.and_eq_true]
    rintro (⟨h, k⟩ | ⟨h, k⟩)
    · exact .step (.step (u := source) (v := review) .here h) k
    · exact .step (.step (u := source) (v := training) .here h) k

/-- Fix the public output, even the entire review trail, and whether the
    source supplied the training port. Actual downstream use can still vary. -/
def access (w : History) := (w.sr, w.ro, w.st)

theorem training_blind_spot {R : Type} (stamp : Bool × Bool × Bool → R) :
    ¬ Exact (fun w => used w = true) (fun _ => ())
      (fun w r => stamp (access w) = r) :=
  same_log (depends := fun w => used w = true) (view := fun _ => ())
    (x := ⟨true,false,true,true⟩) (y := ⟨true,false,true,false⟩)
    (log := access) rfl rfl rfl (by decide) stamp

/-- A coalition of alternative routes can guarantee dependence even
    without a common path. The dual example has no possible joint path,
    although each link can appear in some history. -/
def pairsYes (w : History) : Prop :=
  w = ⟨true,true,false,false⟩ ∨ w = ⟨false,false,true,true⟩

def pairsNo (w : History) : Prop :=
  w = ⟨true,false,true,false⟩ ∨ w = ⟨false,true,false,true⟩

inductive Link where | sr | ro | st | toOut
deriving DecidableEq, Repr

def get {α : Type} (w : Four α) : Link → α
  | .sr => w.sr
  | .ro => w.ro
  | .st => w.st
  | .toOut => w.toOut

/-- Same per-link possibilities everywhere, opposite settled answers. -/
theorem correlations :
    (∀ i b, ∃ w, pairsYes w ∧ get w i = b) ∧
    (∀ i b, ∃ w, pairsNo w ∧ get w i = b) ∧
    (∀ w, pairsYes w → used w = true) ∧ (∀ w, pairsNo w → used w = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i b
    cases i <;> cases b <;> first | exact ⟨_, .inl rfl, rfl⟩ | exact ⟨_, .inr rfl, rfl⟩
  · intro i b
    cases i <;> cases b <;> first | exact ⟨_, .inl rfl, rfl⟩ | exact ⟨_, .inr rfl, rfl⟩
  · rintro w (rfl | rfl) <;> rfl
  · rintro w (rfl | rfl) <;> rfl

/-! ### Receipts with unconstrained blanks -/

inductive Mark where | off | on | blank
deriving DecidableEq, Repr
open Mark

abbrev Card := Four Mark

def fill (b : Bool) : Mark → Bool
  | off => false
  | on => true
  | blank => b

def complete (m : Card) (b : Bool) : History :=
  ⟨fill b m.sr, fill b m.ro, fill b m.st, fill b m.toOut⟩

def ok (m : Mark) (b : Bool) : Bool := (m == blank) || (fill false m == b)

def fits (m : Card) (w : History) : Bool :=
  ok m.sr w.sr && ok m.ro w.ro && ok m.st w.st && ok m.toOut w.toOut

theorem fill_fits (m : Card) (b : Bool) : fits m (complete m b) = true := by
  have each : ∀ x, ok x (fill b x) = true := by intro x; cases x <;> rfl
  simp only [fits, complete, each, Bool.and_self]

def admits (m : Card) (g : Graph Node) : Prop := ∃ w, fits m w = true ∧ graph w = g

theorem envelope (m : Card) :
    Envelope (admits m) (graph (complete m false)) (graph (complete m true)) := by
  refine ⟨⟨_, fill_fits m false, rfl⟩, ⟨_, fill_fits m true, rfl⟩, ?_⟩
  rintro _ ⟨w, agrees, rfl⟩
  have lower : ∀ x b, ok x b = true → fill false x = true → b = true := by
    intro x b; cases x <;> cases b <;> decide
  have upper : ∀ x b, ok x b = true → b = true → fill true x = true := by
    intro x b; cases x <;> cases b <;> decide
  simp only [fits, Bool.and_eq_true] at agrees
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := agrees
  constructor
  · intro x y
    cases x <;> cases y <;> simp only [graph, complete] <;>
      first | exact id | exact lower _ _ a | exact lower _ _ b |
        exact lower _ _ c | exact lower _ _ d
  · intro x y
    cases x <;> cases y <;> simp only [graph, complete] <;>
      first | exact id | exact upper _ _ a | exact upper _ _ b |
        exact upper _ _ c | exact upper _ _ d

def low (m : Card) := used (complete m false)
def high (m : Card) := used (complete m true)
def settled (m : Card) := low m == high m

theorem path_test (m : Card) :
    low m = true ↔ ∀ w, fits m w = true → used w = true := by
  constructor
  · intro yes w hw
    exact (reach_iff _).mp ((dependent_iff (envelope m)).mpr
      ((reach_iff _).mpr yes) _ ⟨w, hw, rfl⟩)
  · exact fun all => all _ (fill_fits m false)

theorem cut_test (m : Card) :
    high m = false ↔ ∀ w, fits m w = true → used w = false := by
  constructor
  · intro no w hw
    refine Bool.eq_false_iff.mpr fun yes => ?_
    have p := (reach_iff w).mpr yes
    have le := ((envelope m).bounds _ ⟨w, hw, rfl⟩).2
    exact Bool.eq_false_iff.mp no ((reach_iff _).mp (p.mono le))
  · exact fun all => all _ (fill_fits m true)

/-- A stopping test, expressed in terms of all full histories. -/
theorem settled_iff (m : Card) :
    settled m = true ↔ ∃ b, ∀ w, fits m w = true → used w = b := by
  simp only [settled, beq_iff_eq]
  constructor
  · intro eq
    cases h : low m with
    | true => exact ⟨true, (path_test m).mp h⟩
    | false => exact ⟨false, (cut_test m).mp (eq.symm.trans h)⟩
  · rintro ⟨b, same⟩
    exact (same _ (fill_fits m false)).trans (same _ (fill_fits m true)).symm

/-! ### Shortest receipts and the price of finding one -/

def links : List Link := [.sr, .ro, .st, .toOut]
def marks : List Mark := [off, on, blank]

def cards : List Card := marks.flatMap fun a => marks.flatMap fun b =>
  marks.flatMap fun c => marks.map fun d => ⟨a,b,c,d⟩

theorem covers (m : Card) : m ∈ cards := by
  have all : ∀ x, x ∈ marks := by intro x; cases x <;> decide
  rcases m with ⟨a,b,c,d⟩
  exact List.mem_flatMap.mpr ⟨a, all a, List.mem_flatMap.mpr ⟨b, all b,
    List.mem_flatMap.mpr ⟨c, all c, List.mem_map.mpr ⟨d, all d, rfl⟩⟩⟩⟩

theorem links_cover (i : Link) : i ∈ links := by cases i <;> decide

def put (m : Card) (i : Link) (x : Mark) : Card :=
  match i with
  | .sr => {m with sr := x}
  | .ro => {m with ro := x}
  | .st => {m with st := x}
  | .toOut => {m with toOut := x}

def learn (m : Card) (i : Link) (b : Bool) := put m i (if b then on else off)

/-- Each branch of a legal query has exactly the intended histories. -/
theorem learn_iff (m : Card) (i : Link) (b : Bool) (fresh : get m i = blank)
    (w : History) :
    fits (learn m i b) w = true ↔ fits m w = true ∧ get w i = b := by
  cases i <;> cases b <;> simp [get] at fresh <;>
    simp [learn, put, fits, get, fresh, ok, fill] <;> grind

def size (m : Card) := (links.filter fun i => get m i != blank).length

def irreducible (m : Card) := settled m &&
  links.all (fun i => get m i == blank || !settled (put m i blank))

def six : List Card :=
  [⟨on,on,blank,blank⟩, ⟨blank,blank,on,on⟩, ⟨off,blank,off,blank⟩,
   ⟨off,blank,blank,off⟩, ⟨blank,off,off,blank⟩, ⟨blank,off,blank,off⟩]

set_option maxHeartbeats 4000000 in
theorem exactly_six (m : Card) : irreducible m = true ↔ m ∈ six := by
  have test : ∀ r ∈ cards, irreducible r = true ↔ r ∈ six := by decide
  exact test m (covers m)

theorem at_least_two (m : Card) (done : settled m = true) : 2 ≤ size m := by
  have test : ∀ r ∈ cards, settled r = true → 2 ≤ size r := by decide
  exact test m (covers m) done

/-- A witness chosen with full knowledge of the world. -/
def exhibit (w : History) : Card :=
  if w.sr && w.ro then ⟨on,on,blank,blank⟩
  else if w.st && w.toOut then ⟨blank,blank,on,on⟩
  else ⟨if w.sr then blank else off, if w.sr then off else blank,
        if w.st then blank else off, if w.st then off else blank⟩

theorem two_suffice (w : History) :
    fits (exhibit w) w = true ∧ settled (exhibit w) = true ∧ size (exhibit w) = 2 := by
  rcases w with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem shortest_iff (w : History) (n : Nat) :
    (∃ m, fits m w = true ∧ settled m = true ∧ size m ≤ n) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨m, _, good, h⟩
    exact Nat.le_trans (at_least_two m good) h
  · intro h
    obtain ⟨okW, done, k⟩ := two_suffice w
    exact ⟨exhibit w, okW, done, k ▸ h⟩

/-- An adaptive strategy of worst-case depth at most n, querying individual
    blanks. The two subtrees need not ask the same next question. The leaf
    condition is correctness against ALL compatible histories. -/
inductive Can : Card → Nat → Prop where
  | stop {m n} (b : Bool) (valid : ∀ w, fits m w = true → used w = b) : Can m n
  | ask {m n} (i : Link) (fresh : get m i = blank)
      (no : Can (learn m i false) n) (yes : Can (learn m i true) n) : Can m (n+1)

/-- Unread links on a route known to be broken have zero cost. -/
def rowCost (a b : Mark) : Nat :=
  if a == off || b == off then 0
  else (if a == blank then 1 else 0) + (if b == blank then 1 else 0)

def cost (m : Card) : Nat :=
  if settled m then 0 else rowCost m.sr m.ro + rowCost m.st m.toOut

def worst (m : Card) (i : Link) : Nat :=
  1 + max (cost (learn m i false)) (cost (learn m i true))

theorem cost_zero (m : Card) : cost m = 0 ↔ settled m = true := by
  have test : ∀ r ∈ cards, cost r = 0 ↔ settled r = true := by decide
  exact test m (covers m)

set_option maxHeartbeats 4000000 in
theorem adversary (m : Card) (i : Link) (fresh : get m i = blank) :
    cost m ≤ worst m i := by
  have test : ∀ r ∈ cards, ∀ j ∈ links, get r j = blank → cost r ≤ worst r j := by
    decide
  exact test m (covers m) i (links_cover i) fresh

set_option maxHeartbeats 4000000 in
theorem best_move (m : Card) (openCard : settled m = false) :
    ∃ i, get m i = blank ∧ worst m i = cost m := by
  have test : ∀ r ∈ cards, settled r = false →
      ∃ j ∈ links, get r j = blank ∧ worst r j = cost r := by decide
  obtain ⟨j, _, good⟩ := test m (covers m) openCard
  exact ⟨j, good⟩

theorem lower_bound {m : Card} {n : Nat} (h : Can m n) : cost m ≤ n := by
  induction h with
  | @stop m _ b valid =>
    rw [(cost_zero m).mpr ((settled_iff m).mpr ⟨b, valid⟩)]
    exact Nat.zero_le _
  | @ask m n i fresh _ _ left right =>
    have bound := adversary m i fresh
    unfold worst at bound
    omega

theorem upper_bound (n : Nat) (m : Card) (h : cost m ≤ n) : Can m n := by
  induction n generalizing m with
  | zero =>
    obtain ⟨b, valid⟩ := (settled_iff m).mp ((cost_zero m).mp (by omega))
    exact .stop b valid
  | succ n ih =>
    cases done : settled m with
    | true =>
      obtain ⟨b, valid⟩ := (settled_iff m).mp done
      exact .stop b valid
    | false =>
      obtain ⟨i, fresh, bound⟩ := best_move m done
      unfold worst at bound
      exact .ask i fresh (ih _ (by omega)) (ih _ (by omega))

theorem adaptive_iff (m : Card) (n : Nat) : Can m n ↔ cost m ≤ n :=
  ⟨lower_bound, upper_bound n m⟩

def empty : Card := ⟨blank,blank,blank,blank⟩

theorem four_in_the_worst_case (n : Nat) : Can empty n ↔ 4 ≤ n := by
  rw [adaptive_iff]; rfl

/-- Counts of records, without any probability model. -/
def tally (p : Card → Bool) := (cards.filter p).length

set_option maxHeartbeats 4000000 in
theorem census :
    cards.Nodup ∧ cards.length = 81 ∧ tally low = 17 ∧ tally (fun r => !high r) = 25 ∧
    tally settled = 42 ∧ tally (fun r => !settled r) = 39 ∧
    [0,1,2,3,4].map (fun k => tally fun r => cost r == k) = [42,20,14,4,1] := by
  decide

end Diamond
end ChainOrCut
