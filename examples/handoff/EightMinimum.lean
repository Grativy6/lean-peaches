import EightGeometry

/-!
# The cost of one unmarked substitution

All probes are chosen before observing the lift. The lower bound allows
an arbitrary decoder and probes from different budgets and balances.
-/

noncomputable section
open Finset HiddenSimplex
open GeometricParity (Probe measure Survives)
namespace EightReadings

variable {n : ℕ}

/-- The received readings y differ from v in at most one position. -/
def Near (y v : Fin n → ℝ) : Prop :=
  ∀ i j, y i ≠ v i → y j ≠ v j → i = j

/-- No slot information is passed to the reconstruction function. -/
def Corrects (plan : Fin n → Probe) : Prop :=
  ∃ f : (Fin n → ℝ) → Probe → ℝ,
    ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (p : Mark 4 → X) (y : Fin n → ℝ), Near y (send plan p) →
      ∀ w, f y w = measure w p

/-- Recover the full geometry, every original slot and the error location.
The predicate flag y is empty for an unchanged packet. -/
def FindsAndFixes (plan : Fin n → Probe) : Prop :=
  ∃ (f : (Fin n → ℝ) → Probe → ℝ) (flag : (Fin n → ℝ) → Fin n → Prop),
    ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (p : Mark 4 → X) (y : Fin n → ℝ), Near y (send plan p) →
      (∀ w, f y w = measure w p) ∧ (∀ i, f y (plan i) = send plan p i) ∧
      (∀ i, flag y i ↔ y i ≠ send plan p i)

theorem flag_iff (plan : Fin n → Probe) : FindsAndFixes plan ↔ Corrects plan := by
  constructor
  · rintro ⟨f, _, h⟩
    refine ⟨f, ?_⟩
    intro X _ _ p y hy
    exact (h p y hy).1
  · rintro ⟨f,h⟩
    refine ⟨f, fun y i => y i ≠ f y (plan i), ?_⟩
    intro X _ _ p y hy
    have good := h p y hy
    refine ⟨good, fun i => good (plan i), ?_⟩
    intro i
    change y i ≠ f y (plan i) ↔ _
    rw [good]
    rfl

theorem eight_suffice (z : Fin 4 → ℤ) : FindsAndFixes (eight z) := by
  refine (flag_iff _).mpr ⟨answer, ?_⟩
  intro X _ _ p y hy
  by_cases changed : ∃ i, y i ≠ send (eight z) p i
  · obtain ⟨i,bad⟩ := changed
    exact (ordinary z p y i (fun j hj => by
      by_contra b
      exact hj (hy j i b bad))).2.2
  · exact (ordinary z p y 0 (fun j _ => by
      by_contra b
      exact changed ⟨j,b⟩)).2.2

/-- Remove any chosen first slot. The remaining plan must still handle a
known erasure. The mixed packet below takes its first entry from q and
all the rest from p, so both possible senders regard it as at most one
substitution away. -/
theorem tail_survives (plan : Fin (n+1) → Probe) (h : Corrects plan) :
    Survives (fun i : Fin n => plan i.succ) := by
  obtain ⟨f,hf⟩ := h
  intro X Y _ _ _ _ p q lost small agree
  let y : Fin (n+1) → ℝ := Fin.cases (send plan q 0) (fun i => send plan p i.succ)
  have left : Near y (send plan p) := by
    have only (i : Fin (n+1)) (e : y i ≠ send plan p i) : i = 0 := by
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact (e rfl).elim
    intro i j hi hj
    exact (only i hi).trans (only j hj).symm
  have right : Near y (send plan q) := by
    have only (i : Fin (n+1)) (e : y i ≠ send plan q i) :
        ∃ j : Fin n, j ∈ lost ∧ i = j.succ := by
      cases i using Fin.cases with
      | zero => exact (e rfl).elim
      | succ j =>
        refine ⟨j, ?_, rfl⟩
        by_contra out
        exact e (agree j out)
    intro i j hi hj
    obtain ⟨a,ha,rfl⟩ := only i hi
    obtain ⟨b,hb,rfl⟩ := only j hj
    exact congrArg Fin.succ (card_le_one.mp small a ha b hb)
  intro w
  exact (hf p y left w).symm.trans (hf q y right w)

/-- Reuse the Porch's lower bound for actual Euclidean configurations. -/
theorem eight_needed (plan : Fin n → Probe) (h : Corrects plan) : 8 ≤ n := by
  cases n with
  | zero =>
    have s : Survives plan := by
      obtain ⟨f,hf⟩ := h
      intro X Y _ _ _ _ p q _ _ _ w
      have empty (v : Fin 0 → ℝ) : Near 0 v := fun i => Fin.elim0 i
      exact (hf p 0 (empty _) w).symm.trans (hf q 0 (empty _) w)
    have bad := GeometricParity.seven_needed _ s
    omega
  | succ m =>
    exact Nat.succ_le_succ (GeometricParity.seven_needed _ (tail_survives plan h))

theorem optimum : IsLeast {m : ℕ | ∃ plan : Fin m → Probe, FindsAndFixes plan} 8 := by
  refine ⟨⟨eight 0, eight_suffice 0⟩, ?_⟩
  rintro m ⟨plan,h⟩
  exact eight_needed plan ((flag_iff plan).mp h)

/-- Any additional slots may repeat a fixed probe. They can be audited
against the restored table just like the first eight. -/
theorem exists_iff (m : ℕ) :
    (∃ plan : Fin m → Probe, FindsAndFixes plan) ↔ 8 ≤ m := by
  constructor
  · rintro ⟨plan,h⟩
    exact eight_needed plan ((flag_iff plan).mp h)
  · intro hm
    let take : Fin 8 → Fin m := Fin.castLE hm
    let plan : Fin m → Probe := fun i => eight 0 (if h : i.val < 8 then ⟨i.val,h⟩ else 0)
    have keep (i : Fin 8) : plan (take i) = eight 0 i := by
      simp [plan, take, i.isLt]
    obtain ⟨f,hf⟩ := (flag_iff _).mp (eight_suffice 0)
    refine ⟨plan,(flag_iff _).mpr ⟨fun y => f (y ∘ take),?_⟩⟩
    intro X _ _ p y hy
    apply hf
    intro i j hi hj
    have eq (a : Fin 8) : send plan p (take a) = send (eight 0) p a := by
      simp only [send, keep]
    rw [← eq i] at hi
    rw [← eq j] at hj
    exact Fin.ext (congrArg (@Fin.val m) (hy _ _ hi hj))

end EightReadings
