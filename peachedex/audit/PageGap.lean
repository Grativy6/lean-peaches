import Paths

/-!
A result on one page may feed a different result from the one the next
page uses. We keep all observed arrows and permit new arrows only within
a page. A completion here is an abstract acyclic graph. It need not be
the body of any Lean proof.

The strict rank hypothesis is on *cross-page* edges. It is checked on the
actual study projection before applying the criterion.
-/
namespace Peach151.PageGap
variable {D P : Type} {page : D → P} {rank : P → Nat} {r s : Rel D}

def Ordered (page : D → P) (rank : P → Nat) (r : Rel D) : Prop :=
  ∀ x y, r x y → page x ≠ page y → rank (page x) < rank (page y)

structure Admitted (page : D → P) (r s : Rel D) : Prop where
  dag : Acyclic s
  keep : ∀ x y, r x y → s x y
  localOnly : ∀ x y, s x y → r x y ∨ page x = page y

/-- A candidate transfer starts at the arrival declaration. Move to an
exit on this page, then use one *observed* arrow to the next page. -/
def Transfer (page : D → P) (r : Rel D) (x z : D) : Prop :=
  ∃ y, page x = page y ∧ (x = y ∨ ¬ Reach r y x) ∧ r y z ∧ page y ≠ page z

def Route (page : D → P) (g : Rel D) (a b : P) : Prop :=
  ∃ x y, page x = a ∧ page y = b ∧ Reach g x y

def Barrier (page : D → P) (g : Rel D) (a b : P) : Prop :=
  ∃ S : D → Prop, (∀ x, page x = a → S x) ∧ (∀ y, page y = b → ¬ S y) ∧
    ∀ x y, S x → g x y → S y

theorem barrier_iff {a b : P} :
    Barrier page r a b ↔ ¬ Route page r a b := by
  constructor
  · rintro ⟨S, left, right, closed⟩ ⟨x, y, hx, hy, h⟩
    exact (cut_iff.mp ⟨S, left x hx, right y hy, closed⟩) h
  · intro h
    refine ⟨fun y => ∃ x, page x = a ∧ Reach r x y,
      fun x hx => ⟨x, hx, .refl⟩, ?_, ?_⟩
    · rintro y hy ⟨x, hx, path⟩
      exact h ⟨x, y, hx, hy, path⟩
    · rintro y z ⟨x, hx, path⟩ edge
      exact ⟨x, hx, .tail path edge⟩

theorem base_admitted (h : Acyclic r) : Admitted page r r :=
  ⟨h, fun _ _ e => e, fun _ _ e => .inl e⟩

private theorem no_back {x y : D} (ok : Acyclic s) (h : Reach s x y) :
    x = y ∨ ¬ Reach s y x := by
  cases h with
  | refl => exact .inl rfl
  | tail path last => exact .inr fun back => ok _ _ last (reach_trans back path)

/-- Compress each within-page segment of an actual path to one possible handoff.
This direction works even if the projected page graph has cycles. -/
theorem compress (ok : Admitted page r s) {x y : D} (h : Reach s x y) :
    ∃ t, Reach (Transfer page r) x t ∧ page t = page y ∧ Reach s t y := by
  induction h with
  | refl => exact ⟨_, .refl, rfl, .refl⟩
  | @tail u v _ edge ih =>
    obtain ⟨t, path, same, last⟩ := ih
    by_cases eq : page u = page v
    · exact ⟨t, path, same.trans eq, .tail last edge⟩
    have old := (ok.localOnly _ _ edge).resolve_right eq
    have safe : t = u ∨ ¬ Reach r u t :=
      (no_back ok.dag last).imp_right fun no back => no (reach_mono ok.keep back)
    exact ⟨v, .tail path ⟨u, same, safe, old, eq⟩, rfl, .refl⟩

private theorem untouched (ord : Ordered page rank r) (k : Nat)
    (edits : ∀ i j, s i j → r i j ∨ (page i = page j ∧ rank (page i) < k))
    {u v : D} (start : k ≤ rank (page u)) (h : Reach s u v) :
    Reach r u v ∧ k ≤ rank (page v) := by
  induction h with
  | refl => exact ⟨.refl, start⟩
  | @tail i j _ edge ih =>
    have old := (edits i j edge).resolve_right (fun t => Nat.not_lt_of_ge ih.2 t.2)
    refine ⟨.tail ih.1 old, ?_⟩
    by_cases same : page i = page j
    · rw [← same]
      exact ih.2
    exact Nat.le_trans ih.2 (Nat.le_of_lt (ord i j old same))

/-- Realize every transfer in ONE acyclic completion. Earlier edits have
strictly smaller rank, so they cannot spoil the next insertion test. -/
theorem realize (acyc : Acyclic r) (ord : Ordered page rank r)
    {x y : D} (route : Reach (Transfer page r) x y) :
    ∃ s, Admitted page r s ∧ Reach s x y ∧
      ∀ i j, s i j → r i j ∨ (page i = page j ∧ rank (page i) < rank (page y)) := by
  induction route with
  | refl => exact ⟨r, base_admitted acyc, .refl, fun _ _ h => .inl h⟩
  | @tail a b _ step ih =>
    obtain ⟨s, ok, path, earlier⟩ := ih
    obtain ⟨c, same, allowed, edge, diff⟩ := step
    have rise : rank (page a) < rank (page b) := same.symm ▸ ord c b edge diff
    have lift : ∀ i j, s i j → r i j ∨ (page i = page j ∧ rank (page i) < rank (page b)) :=
      fun i j e => (earlier i j e).imp_right fun t => ⟨t.1, Nat.lt_trans t.2 rise⟩
    rcases allowed with eq | free
    · subst c
      exact ⟨s, ok, .tail path (ok.keep _ _ edge), lift⟩
    have safe : ¬ Reach s c a := fun back =>
      free (untouched ord _ earlier (Nat.le_of_eq (congrArg rank same)) back).1
    have inc : ∀ i j, s i j → Insert s a c i j := fun _ _ e => .inl e
    refine ⟨Insert s a c, ⟨(insert_iff ok.dag).mpr safe,
      fun i j e => inc i j (ok.keep i j e), ?_⟩,
      .tail (.tail (reach_mono inc path) (.inr ⟨rfl, rfl⟩)) (.inl (ok.keep _ _ edge)), ?_⟩
    · rintro i j (e | ⟨rfl, rfl⟩)
      · exact ok.localOnly _ _ e
      · exact .inr same
    · rintro i j (e | ⟨rfl, rfl⟩)
      · exact lift _ _ e
      · exact .inr ⟨same, rise⟩

theorem possible_iff (acyc : Acyclic r) (ord : Ordered page rank r) (a b : P) :
    (∃ s, Admitted page r s ∧ Route page s a b) ↔ Route page (Transfer page r) a b := by
  constructor
  · rintro ⟨s, ok, x, y, hx, hy, path⟩
    obtain ⟨t, hops, same, _⟩ := compress ok path
    exact ⟨x, t, hx, same.trans hy, hops⟩
  · rintro ⟨x, y, hx, hy, hops⟩
    obtain ⟨s, ok, path, _⟩ := realize acyc ord hops
    exact ⟨s, ok, x, y, hx, hy, path⟩

theorem blocked_iff (acyc : Acyclic r) (ord : Ordered page rank r) (a b : P) :
    (∀ s, Admitted page r s → ¬ Route page s a b) ↔ Barrier page (Transfer page r) a b := by
  rw [barrier_iff, ← possible_iff acyc ord]
  exact ⟨fun h ⟨s, ok, path⟩ => h s ok path, fun h s ok path => h ⟨s, ok, path⟩⟩

theorem mixed_iff (acyc : Acyclic r) (ord : Ordered page rank r) (a b : P) :
    ((∃ s, Admitted page r s ∧ Route page s a b) ∧
     (∃ u, Admitted page r u ∧ ¬ Route page u a b)) ↔
      Route page (Transfer page r) a b ∧ Barrier page r a b := by
  rw [possible_iff acyc ord, barrier_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u, ok, no⟩ ⟨x, y, hx, hy, path⟩
    exact no ⟨x, y, hx, hy, reach_mono ok.keep path⟩
  · exact fun no => ⟨r, base_admitted acyc, no⟩

end Peach151.PageGap

#print axioms Peach151.PageGap.barrier_iff
#print axioms Peach151.PageGap.base_admitted
#print axioms Peach151.PageGap.compress
#print axioms Peach151.PageGap.realize
#print axioms Peach151.PageGap.possible_iff
#print axioms Peach151.PageGap.blocked_iff
#print axioms Peach151.PageGap.mixed_iff
