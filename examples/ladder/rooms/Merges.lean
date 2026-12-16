import Bins

/-! Each incompatible identification has two concrete source records.
Indices on trial are inclusive endpoints in the full grid. The cut
itself removes only stored values. -/
namespace SevenCounters
open CleanPeaches.CorpusReceipt

def bad (x y : Letter) :=
  palette longTable x ≠ palette longTable y ∧ palette alt x ≠ palette alt y
instance (x y : Letter) : Decidable (bad x y) := by unfold bad; infer_instance

def identify (x y z : Letter) := if z = x then y else z

def examplePair : ℕ → ℕ → Case 0 × Case 0
  | 0, 1 => (trial 0 2 2 (by decide +kernel), trial 1 1 1 (by decide +kernel))
  | 0, 3 => (trial 1 4 5 (by decide +kernel), trial 2 2 3 (by decide +kernel))
  | 0, 4 => (trial 1 5 5 (by decide +kernel), trial 2 2 2 (by decide +kernel))
  | 0, 5 => (trial 1 4 4 (by decide +kernel), trial 2 2 2 (by decide +kernel))
  | 0, 6 => (trial 1 3 5 (by decide +kernel), trial 2 30 34 (by decide +kernel))
  | 1, 2 => (trial 0 0 0 (by decide +kernel), trial 1 1 1 (by decide +kernel))
  | 1, 3 => (trial 0 0 2 (by decide +kernel), trial 1 15 17 (by decide +kernel))
  | 1, 4 => (trial 0 0 3 (by decide +kernel), trial 1 15 18 (by decide +kernel))
  | 1, 5 => (trial 0 62 65 (by decide +kernel), trial 1 47 50 (by decide +kernel))
  | 1, 6 => (trial 0 0 2 (by decide +kernel), trial 1 48 50 (by decide +kernel))
  | 2, 3 => (trial 1 4 6 (by decide +kernel), trial 2 31 35 (by decide +kernel))
  | 2, 4 => (trial 1 5 5 (by decide +kernel), trial 2 0 0 (by decide +kernel))
  | 2, 5 => (trial 1 4 4 (by decide +kernel), trial 2 0 0 (by decide +kernel))
  | 2, 6 => (trial 1 4 5 (by decide +kernel), trial 2 6 7 (by decide +kernel))
  | 3, 5 => (trial 1 15 18 (by decide +kernel), trial 2 0 2 (by decide +kernel))
  | 4, 6 => (trial 1 47 50 (by decide +kernel), trial 2 0 2 (by decide +kernel))
  | _, _ => (zero,zero)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 40000000 in
theorem conflict : ∀ x y : Letter, x < y → bad x y →
    let u := (examplePair x y).1
    let v := (examplePair x y).2
    who u ≠ who v ∧ ∀ z, bins (identify x y) u.val.2 z = bins (identify x y) v.val.2 z := by
  decide +kernel

variable {T : Type} [DecidableEq T] {f : Letter → T}

theorem avoided (ok : preserves f) {x y : Letter} (order : x < y)
    (clash : bad x y) : f x ≠ f y := by
  intro eq
  obtain ⟨ne,read⟩ := conflict x y order clash
  have fine : refines (identify x y) f := by
    intro i j h
    have h' (k : Letter) : f (identify x y k) = f k := by
      by_cases hit : k = x
      · simp [identify,hit,eq]
      simp [identify,hit]
    exact (h' i).symm.trans ((congrArg f h).trans (h' j))
  exact ne ((decodes_iff ..).mp (ok 0) _ _ rfl (rebin (funext read) fine))

theorem distinct (ok : preserves f) {x y : Letter} (clash : bad x y) : f x ≠ f y := by
  rcases lt_trichotomy x y with a|a|a
  · exact avoided ok a clash
  · exact (clash.1 (congrArg _ a)).elim
  exact Ne.symm (avoided ok a ⟨Ne.symm clash.1,Ne.symm clash.2⟩)

/-- Every possible edge of one matching meets every edge of the other.
Identifying both would also identify a forbidden pair of endpoints. -/
theorem crossed : ∀ a b c d : Letter,
    palette longTable a ≠ palette longTable b → palette alt c ≠ palette alt d →
    bad a b ∨ bad c d ∨
      ((a = c ∨ a = d ∨ b = c ∨ b = d) ∧
        (bad a c ∨ bad a d ∨ bad b c ∨ bad b d)) := by decide +kernel

theorem pools_iff [Fintype T] (f : Letter → T) :
    preserves f ↔ refines f (palette longTable) ∨ refines f (palette alt) := by
  refine ⟨?_,safe⟩
  intro ok
  by_contra! fail
  rcases fail with ⟨u,v⟩
  unfold refines at u v
  push Not at u v
  obtain ⟨a,b,ab,h⟩ := u
  obtain ⟨c,d,cd,g⟩ := v
  rcases crossed a b c d h g with x|x|⟨touch,diag⟩
  · exact distinct ok x ab
  · exact distinct ok x cd
  have ac : f a = f c := by
    rcases touch with eq|eq|eq|eq <;> subst_vars <;> simp_all
  rcases diag with x|x|x|x
  · exact distinct ok x ac
  · exact distinct ok x (ac.trans cd)
  · exact distinct ok x (ab.symm.trans ac)
  exact distinct ok x (ab.symm.trans (ac.trans cd))

theorem four [Fintype T] (ok : preserves f) : 4 ≤ Fintype.card T := by
  let chosen : Fin 4 → Letter := ![0,1,3,5]
  have all : ∀ i j, i ≠ j → bad (chosen i) (chosen j) := by unfold chosen; decide +kernel
  have inj : Function.Injective (f ∘ chosen) := by
    intro i j e
    by_contra ne
    exact distinct ok (all i j ne) e
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

#print axioms pools_iff
#print axioms four
end SevenCounters
