import Mathlib.Tactic

/-! The original total b is visible. A later input may strengthen the
pressure to u or the turn to v, or supply both. The old bounds remain
valid. Inactive coordinates may use b. -/
namespace RingLab.Later

def value (b d u v : ℕ) := min (b - 2*d) u + 2*min d v
def answer (b t d u v : ℕ) : Prop := value b d u v ≤ t

/-- When b > t, either the pressure update, the turn update, or their
combination can cross the cutoff. -/
theorem alternatives {b t d u v : ℕ} (hd : 2*d ≤ b) :
    answer b t d u v ↔
    b ≤ t ∨ u+2*v ≤ t ∨ u+2*d ≤ t ∨ b-2*d+2*v ≤ t := by
  unfold answer value
  omega

/-- For a failing original total, d is identifiable outside this one
interval of indistinguishable splits. hi is the first index to its right. -/
def lo (t : ℕ) := t/2+1
def hi (b t : ℕ) := (b-t+1)/2
def saved (b t : ℕ) := hi b t - (lo t+1)
def size (b t : ℕ) := if b ≤ t then 1 else b/2 + 1 - saved b t
def code (b t d : ℕ) := if b ≤ t then 0 else d - min (d-lo t) (saved b t)
def representative (b t i : ℕ) := if i ≤ lo t then i else i+saved b t

theorem range {b t d : ℕ} (hd : 2*d ≤ b) : code b t d < size b t := by
  unfold code size saved lo hi
  split <;> omega

theorem onto {b t i : ℕ} (h : i < size b t) :
    2*representative b t i ≤ b ∧ code b t (representative b t i) = i := by
  unfold code representative saved hi lo
  unfold size saved hi lo at h
  split_ifs at h ⊢ <;> omega

theorem same {b t d e : ℕ} (hd : 2*d ≤ b) (he : 2*e ≤ b) :
    code b t d = code b t e ↔
      b ≤ t ∨ d = e ∨ (t < 2*d ∧ t < b-2*d ∧ t < 2*e ∧ t < b-2*e) := by
  unfold code saved hi lo
  split_ifs <;> omega

/-- Explicit separating question for two ordered splits. Unchanged
coordinates need no update at all. -/
theorem separate {b t d e : ℕ} (hd : 2*d ≤ b) (he : 2*e ≤ b) (lt : d < e)
    (neq : code b t d ≠ code b t e) :
    (answer b t d (t-2*d) b ∧ ¬answer b t e (t-2*d) b) ∨
    (answer b t e b ((t-(b-2*e))/2) ∧ ¬answer b t d b ((t-(b-2*e))/2)) := by
  rw [ne_eq,same hd he] at neq
  simp only [alternatives hd,alternatives he]
  omega

theorem code_iff {b t d e : ℕ} (hd : 2*d ≤ b) (he : 2*e ≤ b) :
    code b t d = code b t e ↔ ∀ u v, answer b t d u v ↔ answer b t e u v := by
  constructor
  · intro h u v
    rw [same hd he] at h
    rw [alternatives hd,alternatives he]
    omega
  · intro h
    by_contra bad
    rcases lt_or_gt_of_ne (show d ≠ e from fun a => bad (a ▸ rfl)) with lt|lt
    · rcases separate hd he lt bad with ⟨yes,no⟩|⟨yes,no⟩
      · exact no ((h _ _).mp yes)
      · exact no ((h _ _).mpr yes)
    · rcases separate he hd lt (Ne.symm bad) with ⟨yes,no⟩|⟨yes,no⟩
      · exact no ((h _ _).mpr yes)
      · exact no ((h _ _).mp yes)

theorem decode {b t d : ℕ} (h : 2*d ≤ b) (u v : ℕ) :
    answer b t (representative b t (code b t d)) u v ↔ answer b t d u v := by
  obtain ⟨legal,eq⟩ := onto (range (t:=t) h)
  exact (code_iff legal h).mp eq u v

theorem necessary {b t : ℕ} {α : Type*} [Fintype α] (receipt : ℕ → α)
    (sound : ∀ d e, 2*d ≤ b → 2*e ≤ b → receipt d = receipt e →
      ∀ u v, answer b t d u v ↔ answer b t e u v) :
    size b t ≤ Fintype.card α := by
  let f := fun i : Fin (size b t) => receipt (representative b t i)
  have inj : Function.Injective f := by
    intro i j h
    obtain ⟨a,c⟩ := onto i.isLt
    obtain ⟨d,g⟩ := onto j.isLt
    have e := (code_iff (t:=t) a d).mpr (sound _ _ a d h)
    rw [c,g] at e
    exact Fin.ext e
  simpa using Fintype.card_le_of_injective f inj

/-- After a common update both individual best bounds are known to the
receiver as additional evidence. Order and repetition cannot affect them. -/
theorem compose (b d u v w z : ℕ) :
    min (min (b-2*d) u) w + 2 * min (min d v) z =
      value b d (min u w) (min v z) := by
  simp only [value,min_assoc]

theorem full {b t : ℕ} (low : b/2 ≤ t) (high : t < b) : size b t = b/2+1 := by
  unfold size saved hi lo
  split <;> omega

theorem examples : size 137 137 = 1 ∧ size 137 136 = 69 ∧
    size 137 30 = 32 ∧ size 137 0 = 2 ∧ size 136 0 = 3 := by decide


def merge (x y : ℕ × ℕ) := (min x.1 y.1, min x.2 y.2)

def applyWord (x : ℕ × ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => x
  | y :: ys => applyWord (merge x y) ys

theorem accumulate (x y : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    applyWord (merge x y) l = merge x (applyWord y l) := by
  induction l generalizing y with
  | nil => rfl
  | cons z zs ih =>
    have assoc : merge (merge x y) z = merge x (merge y z) := by simp [merge,min_assoc]
    change applyWord (merge (merge x y) z) zs = merge x (applyWord (merge y z) zs)
    rw [assoc,ih]

def after (b t d : ℕ) (l : List (ℕ × ℕ)) :=
  let x := applyWord (b-2*d,d) l
  x.1 + 2*x.2 ≤ t

theorem after_eq {b d : ℕ} (hd : 2*d ≤ b) (t : ℕ) (l : List (ℕ × ℕ)) :
    after b t d l ↔ answer b t d (applyWord (b,b) l).1 (applyWord (b,b) l).2 := by
  have neutral : merge (b-2*d,d) (b,b) = (b-2*d,d) :=
    Prod.ext (min_eq_left (by change b-2*d ≤ b; omega)) (min_eq_left (by change d ≤ b; omega))
  have h := accumulate (b-2*d,d) (b,b) l
  rw [neutral] at h
  unfold after
  rw [h]
  rfl

/-- A single update already distinguishes every distinguishable pair.
All finite sequences are covered, with no fixed horizon in the proof. -/
theorem words {b t d e : ℕ} (hd : 2*d ≤ b) (he : 2*e ≤ b) :
    code b t d = code b t e ↔ ∀ l, after b t d l ↔ after b t e l := by
  rw [code_iff hd he]
  constructor
  · intro h l
    rw [after_eq hd,after_eq he]
    exact h _ _
  · intro h u v
    exact h [(u,v)]

#print axioms accumulate
#print axioms after_eq
#print axioms words

#print axioms alternatives
#print axioms range
#print axioms onto
#print axioms same
#print axioms separate
#print axioms code_iff
#print axioms decode
#print axioms necessary
#print axioms compose
#print axioms full
#print axioms examples
end RingLab.Later
