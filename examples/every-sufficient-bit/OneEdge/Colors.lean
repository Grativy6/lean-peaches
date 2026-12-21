import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Shared messages as proper colorings

A world determines the data each named observer sees and the answer it needs.
The sender knows the world. Every observer receives the same message.
-/

namespace OneEdge
open SimpleGraph

structure Task (W O D : Type) where
  see : W → O → D
  want : W → O → Prop

namespace Task
variable {W O D C : Type} (T : Task W O D)

/-- A single observer must witness both equality of data and disagreement. -/
def conflict : SimpleGraph W where
  Adj x y := ∃ o, T.see x o = T.see y o ∧ ¬ (T.want x o ↔ T.want y o)
  symm := ⟨by
    rintro x y ⟨o, same, diff⟩
    exact ⟨o, same.symm, fun e => diff e.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨_, _, diff⟩
    exact diff Iff.rfl⟩

/-- A given encoding works with a single decoder on the entire domain. -/
def Sufficient (code : W → C) : Prop :=
  ∃ decode : O → D → C → Prop, ∀ x o, decode o (T.see x o) (code x) ↔ T.want x o

def Proper (code : W → C) : Prop :=
  ∀ ⦃x y⦄, T.conflict.Adj x y → code x ≠ code y

/-- Accept exactly the observations and messages realized by a positive world. -/
def witnessDecoder (code : W → C) (o : O) (d : D) (m : C) : Prop :=
  ∃ x, T.see x o = d ∧ code x = m ∧ T.want x o

theorem witness_correct {code : W → C} (h : T.Proper code) (x : W) (o : O) :
    T.witnessDecoder code o (T.see x o) (code x) ↔ T.want x o := by
  constructor
  · rintro ⟨y, same, eq, yes⟩
    by_contra no
    exact h (x := y) (y := x) ⟨o, same, fun e => no (e.mp yes)⟩ eq
  · exact fun yes => ⟨x, rfl, rfl, yes⟩

/-- Necessity and sufficiency, for any message alphabet. -/
theorem sufficient_iff_proper (code : W → C) :
    T.Sufficient code ↔ T.Proper code := by
  constructor
  · rintro ⟨decode, ok⟩ x y ⟨o, same, diff⟩ eq
    apply diff
    rw [← ok x o, ← ok y o, same, eq]
  · exact fun h => ⟨T.witnessDecoder code, T.witness_correct h⟩

theorem exists_iff_coloring :
    (∃ code : W → C, T.Sufficient code) ↔ Nonempty (T.conflict.Coloring C) := by
  constructor
  · rintro ⟨code, h⟩
    exact ⟨Coloring.mk code (fun edge => ((T.sufficient_iff_proper _).mp h) edge)⟩
  · rintro ⟨c⟩
    exact ⟨c, (T.sufficient_iff_proper _).mpr fun _ _ e => c.valid e⟩

/-- With a one-symbol alphabet no two worlds can be separated. -/
theorem zero_iff :
    T.Sufficient (fun _ => ()) ↔ ∀ x y, ¬ T.conflict.Adj x y := by
  rw [T.sufficient_iff_proper]
  exact ⟨fun h x y e => h e rfl, fun h x y e => (h x y e).elim⟩

section Binary
variable {ref code : W → Bool}

private theorem step (a b c d : Bool) (h : a ≠ b) (k : c ≠ d) :
    (a ^^ c) = (b ^^ d) := by decide +revert

private theorem cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by decide +revert

private theorem preserve (a b m : Bool) (h : a ≠ b) :
    (a ^^ m) ≠ (b ^^ m) := by decide +revert

/-- The XOR of any two proper binary assignments is constant along a walk. -/
theorem walk_xor (hr : T.Proper ref) (hc : T.Proper code)
    {x y : W} (p : T.conflict.Walk x y) :
    (ref x ^^ code x) = (ref y ^^ code y) := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (step _ _ _ _ (hr e) (hc e)).trans ih

/-- Each component chooses whether to keep or invert the reference color. -/
def paint (base : W → Bool) (mask : T.conflict.ConnectedComponent → Bool) (x : W) : Bool :=
  base x ^^ mask (T.conflict.connectedComponentMk x)

theorem paint_proper (hr : T.Proper ref) (mask : T.conflict.ConnectedComponent → Bool) :
    T.Proper (T.paint ref mask) := by
  intro x y edge
  unfold paint
  rw [ConnectedComponent.sound edge.reachable]
  exact preserve _ _ _ (hr edge)

def orientation (hr : T.Proper ref) (hc : T.Proper code) :
    T.conflict.ConnectedComponent → Bool :=
  ConnectedComponent.lift (fun x => ref x ^^ code x) fun _ _ p _ => T.walk_xor hr hc p

/-- A bijection, including isolated vertices and the empty world type. -/
def bitEquiv (hr : T.Sufficient ref) :
    (T.conflict.ConnectedComponent → Bool) ≃ {b : W → Bool // T.Sufficient b} where
  toFun m := ⟨T.paint ref m, (T.sufficient_iff_proper _).mpr
    (T.paint_proper ((T.sufficient_iff_proper _).mp hr) m)⟩
  invFun b := T.orientation ((T.sufficient_iff_proper _).mp hr)
    ((T.sufficient_iff_proper _).mp b.property)
  left_inv m := by
    funext c
    induction c using ConnectedComponent.ind with
    | _ x => exact cancel (ref x) (m (T.conflict.connectedComponentMk x))
  right_inv b := by
    apply Subtype.ext
    funext x
    exact cancel (ref x) (b.val x)

theorem classify (hr : T.Sufficient ref) (b : W → Bool) :
    T.Sufficient b ↔ ∃! m : T.conflict.ConnectedComponent → Bool, T.paint ref m = b := by
  constructor
  · intro ok
    let e := T.bitEquiv hr
    let z : {f : W → Bool // T.Sufficient f} := ⟨b, ok⟩
    refine ⟨e.symm z, congrArg Subtype.val (e.apply_symm_apply z), ?_⟩
    intro m hm
    exact e.injective ((show e m = z from Subtype.ext hm).trans (e.apply_symm_apply z).symm)
  · rintro ⟨m, rfl, _⟩
    exact (T.bitEquiv hr m).property

theorem count [Finite W] (hr : T.Sufficient ref) :
    Nat.card {b : W → Bool // T.Sufficient b} = 2 ^ Nat.card T.conflict.ConnectedComponent := by
  rw [Nat.card_congr (T.bitEquiv hr).symm, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- In different components any pair of prescribed outputs can occur together. -/
theorem independent (hr : T.Sufficient ref) {x y : W} (h : ¬ T.conflict.Reachable x y)
    (a b : Bool) : ∃ code : W → Bool, T.Sufficient code ∧ code x = a ∧ code y = b := by
  classical
  let m := fun c : T.conflict.ConnectedComponent =>
    if c = T.conflict.connectedComponentMk x then ref x ^^ a else ref y ^^ b
  have ne : T.conflict.connectedComponentMk y ≠ T.conflict.connectedComponentMk x :=
    fun eq => h (ConnectedComponent.exact eq.symm)
  refine ⟨T.paint ref m, (T.bitEquiv hr m).property, ?_, ?_⟩
  · unfold paint m
    rw [ite_eq_left rfl, cancel]
  · unfold paint m
    rw [ite_eq_right ne, cancel]

/-- Reachability captures *all* forced pairwise parity relations. -/
theorem forced_iff (hr : T.Sufficient ref) (x y : W) :
    T.conflict.Reachable x y ↔
      ∀ b : W → Bool, T.Sufficient b → (b x ^^ b y) = (ref x ^^ ref y) := by
  constructor
  · rintro ⟨p⟩ b hb
    have h := T.walk_xor ((T.sufficient_iff_proper _).mp hr) ((T.sufficient_iff_proper _).mp hb) p
    have swap : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (b ^^ d) = (a ^^ c) := by decide
    exact swap _ _ _ _ h
  · intro h
    by_contra hn
    obtain ⟨b, hb, hx, hy⟩ := T.independent hr hn false (!(ref x ^^ ref y))
    have eq := h b hb
    rw [hx, hy] at eq
    cases e : ref x ^^ ref y <;> simp [e] at eq

end Binary
end Task
end OneEdge
