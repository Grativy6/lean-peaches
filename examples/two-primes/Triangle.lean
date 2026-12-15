import Mathlib.Tactic

/-! A sender with access to the reading and a sender with only the answer.
Each question is deterministic on the declared finite set. -/
namespace PrimeWorkshop.Triangle

abbrev Answer := Bool × Bool × Bool
def allowed (d : ℕ) := d%7 != 0 && d%11 != 0 && d%19 != 0
def raw (d : ℕ) := (d^2%7, d^2%11, d^2%19)
def square (p d : ℕ) := decide ((d%p)^(p/2)%p = 1)
def answer (d : ℕ) : Answer := (square 7 d, square 11 d, square 19 d)

def Works {R : Type} (D : ℕ) (r : ℕ → R) : Prop :=
  ∀ a b, a ≤ D → b ≤ D → allowed a → allowed b →
    raw a = raw b → r a = r b → answer a = answer b

def check {R : Type} [DecidableEq R] (D : ℕ) (r : ℕ → R) : Bool :=
  (List.range (D+1)).all fun a => (List.range a).all fun b =>
    if allowed a && allowed b && raw a == raw b then
      decide (r a = r b → answer a = answer b)
    else true

theorem checked {R : Type} [DecidableEq R] {D : ℕ} {r : ℕ → R}
    (pass : check D r) : Works D r := by
  simp only [check,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at pass
  intro a b ha hb va vb f m
  rcases lt_trichotomy a b with lt|eq|gt
  · have k := pass b (by omega) a lt
    symm
    simpa [va,vb,f.symm,m.symm] using k
  · rw [eq]
  · have k := pass a (by omega) b gt
    simpa [va,vb,f,m] using k

def first (g : Answer) := decide (g.2.1 = g.2.2)
def two (g : Answer) := g.2
def routed (r : ℕ × ℕ × ℕ) (g : Answer) := if r.2.1 = 4 then g.2.2 else g.1

set_option maxHeartbeats 4000000 in
theorem through_107 : Works 107 (first ∘ answer) :=
  checked (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem through_114 : Works 114 (fun d => routed (raw d) (answer d)) :=
  checked (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem through_115 : Works 115 (two ∘ answer) :=
  checked (by decide +kernel)

theorem shorter {D E : ℕ} {R : Type} {r : ℕ → R} (ok : Works E r) (le : D ≤ E) :
    Works D r := fun a b ha hb => ok a b (ha.trans le) (hb.trans le)

private theorem triangle {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) : False := by
  revert ab bc ca
  cases a <;> cases b <;> cases c <;> decide

/-- The first cap at which the sender must see more than the answer
to perform a one-bit handoff. -/
theorem blind_iff (D : ℕ) : (∃ code : Answer → Bool, Works D (code ∘ answer)) ↔ D ≤ 107 := by
  refine ⟨?_,fun le => ⟨first,shorter through_107 le⟩⟩
  rintro ⟨code,ok⟩
  by_contra! large
  have edge (a b : ℕ) (ha : a ≤ D) (hb : b ≤ D) (ca : allowed a) (cb : allowed b)
      (eq : raw a = raw b) (diff : answer a ≠ answer b) :
      code (answer a) ≠ code (answer b) := fun h => diff (ok a b ha hb ca cb eq h)
  have e₁ := edge 29 48 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
  have e₂ := edge 108 101 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
  have e₃ := edge 61 72 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
  exact triangle e₁ e₂ e₃

theorem one_iff (D : ℕ) : (∃ r : ℕ → Bool, Works D r) ↔ D ≤ 114 := by
  refine ⟨?_,fun le => ⟨_,shorter through_114 le⟩⟩
  rintro ⟨r,ok⟩
  by_contra! large
  have edge (a b : ℕ) (ha : a ≤ D) (hb : b ≤ D) (ca : allowed a) (cb : allowed b)
      (eq : raw a = raw b) (diff : answer a ≠ answer b) :
      r a ≠ r b := fun h => diff (ok a b ha hb ca cb eq h)
  exact triangle (edge 39 94 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide))
    (edge 94 115 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide))
    (edge 115 39 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide))

#print axioms through_107
#print axioms through_114
#print axioms through_115
#print axioms blind_iff
#print axioms one_iff
end PrimeWorkshop.Triangle
