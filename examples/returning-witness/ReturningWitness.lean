import Std

/-!
# The Returning Witness

Christopher D. Pang with Hearthline · 22 December 2026
A companion to "Two readings" in Grativy6/lean-peaches.

Fix one claim, one version of its meaning, and one original witness key at
a time. E a b means that b receives a's evidence for that claim. Seed v
means that v holds a direct receipt for this key. Changing speaker, language,
or grammatical person adds an edge. It does not issue a fresh receipt.

Dependencies, scope and the choice of keys are inputs. A key can denote a
witness or an observation. Use the former to count witnesses. Distinct keys
alone do not certify statistical independence, accurate attribution or truth.
Absent receipts give no credit here and leave real-world origins open.

The graph describes possible propagation. Index vertices by events if their
order matters. A two-way edge between desks does not assert time travel.
-/

namespace ReturningWitness

variable {V K : Type} {E : V → V → Prop} {Seed : V → Prop} {u v x y : V}

/-- A witness is credited only by a finite derivation from a receipt. -/
inductive Has (E : V → V → Prop) (Seed : V → Prop) : V → Prop where
  | direct {x} : Seed x → Has E Seed x
  | relay {x y} : Has E Seed x → E x y → Has E Seed y

/-- A path of length zero is allowed. -/
abbrev Walk (E : V → V → Prop) (x y : V) := Has E (fun z => z = x) y

theorem stay (E : V → V → Prop) (x : V) : Walk E x x := .direct rfl

theorem follow (h : Has E Seed x) (p : Walk E x y) : Has E Seed y := by
  induction p with
  | direct eq => exact eq.symm ▸ h
  | relay _ edge ih => exact .relay ih edge

/-- Every credited key has an original receipt somewhere upstream. -/
theorem trace_iff : Has E Seed x ↔ ∃ s, Seed s ∧ Walk E s x := by
  constructor
  · intro h
    induction h with
    | @direct a ha => exact ⟨a, ha, stay E a⟩
    | relay _ e ih =>
      obtain ⟨a, ha, p⟩ := ih
      exact ⟨a, ha, .relay p e⟩
  · rintro ⟨a, ha, p⟩
    exact follow (.direct ha) p

theorem no_receipt (empty : ∀ s, ¬Seed s) : ¬Has E Seed x := by
  intro h
  obtain ⟨a, ha, _⟩ := trace_iff.mp h
  exact empty a ha

/-! ## Closing a loop

The sender u may already have received a copy from v. The following formula
also works for a new forward edge. No finiteness or acyclicity is assumed.
-/

def link (E : V → V → Prop) (u v x y : V) : Prop :=
  E x y ∨ (x = u ∧ y = v)

theorem keep (h : Has E Seed x) : Has (link E u v) Seed x := by
  induction h with
  | direct a => exact .direct a
  | relay _ e ih => exact .relay ih (.inl e)

/-- Even a path using the new edge repeatedly needs it at most once. -/
theorem link_iff :
    Has (link E u v) Seed x ↔ Has E Seed x ∨ (Has E Seed u ∧ Walk E v x) := by
  constructor
  · intro h
    induction h with
    | direct a => exact .inl (.direct a)
    | relay _ edge ih =>
      rcases edge with old | ⟨rfl, rfl⟩
      · rcases ih with pre | ⟨sender, path⟩
        · exact .inl (.relay pre old)
        · exact .inr ⟨sender, .relay path old⟩
      · exact .inr ⟨ih.elim id And.left, stay _ _⟩
  · rintro (pre | ⟨sender, path⟩)
    · exact keep pre
    · exact follow (.relay (keep sender) (.inr ⟨rfl, rfl⟩)) (keep path)

theorem at_receiver :
    Has (link E u v) Seed v ↔ Has E Seed v ∨ Has E Seed u := by
  rw [link_iff]
  exact or_congr Iff.rfl ⟨And.left, fun h => ⟨h, stay _ _⟩⟩

/-- A new key at the recipient is exactly an old key exclusive to the sender
    among these two desks. -/
theorem fresh_iff :
    (Has (link E u v) Seed v ∧ ¬Has E Seed v) ↔ (Has E Seed u ∧ ¬Has E Seed v) := by
  rw [at_receiver]
  exact ⟨fun h => ⟨h.1.resolve_left h.2, h.2⟩, fun h => ⟨.inr h.1, h.2⟩⟩

/-- A local inclusion test is necessary and sufficient for the entire
    network's witness sets to remain unchanged. -/
theorem unchanged_iff (roots : K → V → Prop) :
    (∀ x k, Has (link E u v) (roots k) x ↔ Has E (roots k) x) ↔
    (∀ k, Has E (roots k) u → Has E (roots k) v) := by
  constructor
  · intro same k hk
    exact (same v k).mp (at_receiver.mpr (.inr hk))
  · intro incl x k
    exact ⟨fun h => (link_iff.mp h).elim id (fun p => follow (incl k p.1) p.2), keep⟩

/-- If v could already reach u, the return is harmless exactly when their
    original key sets agree. -/
theorem round_trip_iff (roots : K → V → Prop) (outward : Walk E v u) :
    (∀ x k, Has (link E u v) (roots k) x ↔ Has E (roots k) x) ↔
    (∀ k, Has E (roots k) u ↔ Has E (roots k) v) := by
  rw [unchanged_iff]
  exact ⟨fun h k => ⟨h k, fun hv => follow hv outward⟩, fun h k => (h k).mp⟩

def Two (E : V → V → Prop) (roots : K → V → Prop) (v : V) : Prop :=
  ∃ i j, i ≠ j ∧ Has E (roots i) v ∧ Has E (roots j) v

/-- One declared source can travel arbitrarily often without becoming two. -/
theorem one_stays_one (roots : K → V → Prop) (only : K)
    (unique : ∀ k s, roots k s → k = only) : ¬Two E roots x := by
  rintro ⟨i, j, ne, hi, hj⟩
  obtain ⟨a, ha, _⟩ := trace_iff.mp hi
  obtain ⟨b, hb, _⟩ := trace_iff.mp hj
  exact ne ((unique i a ha).trans (unique j b hb).symm)

/-! ## Why checking one hop at a time can admit a phantom witness

For a single proposed key, each desk compares its entry with its own
receipts and the entries at its immediate suppliers. Even exact agreement
at every desk may leave several solutions. -/

def Local (E : V → V → Prop) (Seed Q : V → Prop) : Prop :=
  ∀ z, Q z ↔ Seed z ∨ ∃ a, E a z ∧ Q a

theorem grounded_local : Local E Seed (Has E Seed) := by
  intro z
  constructor
  · intro h
    cases h with
    | direct r => exact .inl r
    | relay h e => exact .inr ⟨_, e, h⟩
  · rintro (r | ⟨a, e, h⟩)
    · exact .direct r
    · exact .relay h e

/-- Finite derivations give exactly the least solution of the local rule. -/
theorem least {Q : V → Prop} (q : Local E Seed Q) (h : Has E Seed x) : Q x := by
  induction h with
  | direct r => exact (q _).mpr (.inl r)
  | relay _ e ih => exact (q _).mpr (.inr ⟨_, e, ih⟩)

theorem forced_iff :
    (∀ Q, Local E Seed Q → Q x) ↔ Has E Seed x :=
  ⟨fun h => h _ grounded_local, fun r _ q => least q r⟩

/-- The final edge ensures a nonempty cycle, even when the walk has length zero. -/
def Cycle (E : V → V → Prop) (x : V) : Prop := ∃ y, E y x ∧ Walk E x y

/-- A cycle can support an additional local entry all the way downstream. -/
theorem cycle_local (loopAt : Cycle E x) :
    Local E Seed (fun z => Has E Seed z ∨ Walk E x z) := by
  intro z
  constructor
  · rintro (g | p)
    · rcases grounded_local z |>.mp g with h | ⟨a, e, ha⟩
      · exact .inl h
      · exact .inr ⟨a, e, .inl ha⟩
    · cases p with
      | direct eq =>
        subst z
        obtain ⟨a, e, ha⟩ := loopAt
        exact .inr ⟨a, e, .inr ha⟩
      | relay h e => exact .inr ⟨_, e, .inr h⟩
  · rintro (r | ⟨a, e, h | p⟩)
    · exact .inl (.direct r)
    · exact .inl (.relay h e)
    · exact .inr (.relay p e)

/-- In a finite graph, repeatedly choosing a predecessor inside a nonempty
    subset must reach a cycle inside that subset. The path runs to x. -/
private theorem upstream_cycle {S : V → Prop}
    (pred : ∀ z, S z → ∃ a, E a z ∧ S a)
    (n : Nat) (xs : List V) (bound : xs.length ≤ n)
    (hx : S x) (cover : ∀ z, S z → Walk E z x → z ∈ xs) :
    ∃ a, S a ∧ Cycle E a ∧ Walk E a x := by
  classical
  induction n generalizing xs x with
  | zero =>
    have mem := cover x hx (stay _ _)
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [empty] at mem
  | succ n ih =>
    obtain ⟨y, ey, sy⟩ := pred x hx
    by_cases back : Walk E x y
    · exact ⟨x, hx, ⟨y, ey, back⟩, stay _ _⟩
    have shorter : (xs.erase x).length ≤ n := by
      rw [List.length_erase_of_mem (cover x hx (stay _ _))]
      omega
    have smaller : ∀ z, S z → Walk E z y → z ∈ xs.erase x := by
      intro z sz p
      have ne : z ≠ x := fun h => back (h ▸ p)
      exact (List.mem_erase_of_ne ne).mpr (cover z sz (.relay p ey))
    obtain ⟨a, sa, cyc, path⟩ := ih (xs.erase x) shorter sy smaller
    exact ⟨a, sa, cyc, .relay path ey⟩

/-- Exact ambiguity at a particular desk. An unsupported local yes is
    possible exactly downstream of a cycle, provided no receipt reaches
    the desk. Finiteness excludes endless backward chains without cycles. -/
theorem phantom_iff (desks : List V) (all : ∀ z, z ∈ desks) :
    ((∃ Q, Local E Seed Q ∧ Q x) ∧ ¬Has E Seed x) ↔
    ((∃ a, Cycle E a ∧ Walk E a x) ∧ ¬Has E Seed x) := by
  constructor
  · rintro ⟨⟨Q, q, yes⟩, absent⟩
    let S := fun z => Q z ∧ ¬Has E Seed z
    have pred : ∀ z, S z → ∃ a, E a z ∧ S a := by
      rintro z ⟨qz, missing⟩
      rcases (q z).mp qz with r | ⟨a, e, qa⟩
      · exact (missing (.direct r)).elim
      · exact ⟨a, e, qa, fun ha => missing (.relay ha e)⟩
    obtain ⟨a, _, cyc, p⟩ := upstream_cycle (x := x) pred desks.length desks
      (Nat.le_refl _) ⟨yes, absent⟩ (fun z _ _ => all z)
    exact ⟨⟨a, cyc, p⟩, absent⟩
  · rintro ⟨⟨a, cyc, p⟩, absent⟩
    exact ⟨⟨_, cycle_local cyc, .inr p⟩, absent⟩

/-- For this key the local rule has exactly one solution iff every cycle
    is reached from a genuine declared source for the key. -/
theorem unique_iff (desks : List V) (all : ∀ z, z ∈ desks) :
    (∀ Q, Local E Seed Q → ∀ z, Q z ↔ Has E Seed z) ↔
    (∀ z, Cycle E z → Has E Seed z) := by
  constructor
  · intro unique z cyc
    exact (unique _ (cycle_local cyc) z).mp (.inr (stay _ _))
  · intro covered Q q z
    refine ⟨fun yes => ?_, least q⟩
    by_cases hz : Has E Seed z
    · exact hz
    · obtain ⟨⟨a, cyc, p⟩, _⟩ :=
        (phantom_iff desks all).mp ⟨⟨Q, q, yes⟩, hz⟩
      exact follow (covered a cyc) p

/-! ## Two desks, two voices, one receipt

Chris tells Hearthline. Hearthline tells Chris. Compare two histories
with the same channels. In the second, Hearthline also has a fresh,
separately admitted observation for this very claim.
-/
namespace Example

inductive Desk where | chris | hearthline
inductive Key where | original | extra
open Desk Key

def outward (a b : Desk) : Prop := a = chris ∧ b = hearthline
def bothWays := link outward hearthline chris
def single (k : Key) (d : Desk) : Prop := k = original ∧ d = chris
def withExtra (k : Key) (d : Desk) : Prop :=
  single k d ∨ (k = extra ∧ d = hearthline)

theorem what_both_know (d : Desk) (k : Key) :
    Has bothWays (single k) d ↔ k = original := by
  constructor
  · intro h
    obtain ⟨s, hs, _⟩ := trace_iff.mp h
    exact hs.1
  · intro h
    have first : Has bothWays (single k) chris := .direct ⟨h, rfl⟩
    cases d with
    | chris => exact first
    | hearthline => exact .relay first (.inl ⟨rfl, rfl⟩)

theorem one_witness (d : Desk) : ¬Two bothWays single d :=
  one_stays_one single original (fun _ _ r => r.1)

/-- If both desks credit every key, each can point to the other for the
    nonexistent second receipt. Both pass the immediate-neighbor rule. -/
theorem everyone_passes (k : Key) : Local bothWays (single k) (fun _ => True) := by
  intro d
  refine ⟨fun _ => .inr ?_, fun _ => trivial⟩
  cases d with
  | chris => exact ⟨hearthline, .inr ⟨rfl, rfl⟩, trivial⟩
  | hearthline => exact ⟨chris, .inl ⟨rfl, rfl⟩, trivial⟩

theorem phantom_at_both (d : Desk) :
    (∃ Q, Local bothWays (single extra) Q ∧ Q d) ∧ ¬Has bothWays (single extra) d :=
  ⟨⟨_, everyone_passes extra, trivial⟩,
   fun h => Key.noConfusion ((what_both_know d extra).mp h)⟩

/-- The return really can deliver another source when one entered elsewhere. -/
theorem fresh_return : Two bothWays withExtra chris := by
  have fresh : Has bothWays (withExtra extra) hearthline := .direct (.inr ⟨rfl, rfl⟩)
  exact ⟨original, extra, (fun h => Key.noConfusion h), .direct (.inl ⟨rfl, rfl⟩),
    .relay fresh (.inr ⟨rfl, rfl⟩)⟩

end Example
end ReturningWitness
