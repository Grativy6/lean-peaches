import Paths

/-! Three answers to a strict prerequisite question.
    Any proposal may be asked. A verdict is a further obligation.
    Only acyclicity is being tested. No conclusion about the historical record follows. -/
namespace Peach151
variable {W A : Type}

/-- A scope retains whole candidate graphs, never just marginal link readings. -/
structure Scope (W : Type) where
  admits : W → Prop
  live : ∃ w, admits w

/-- In every base history the proposed edge is absent and strict ancestry is acyclic. -/
structure Proposal (W A : Type) where
  graph : W → Rel A
  parent : A
  child : A
  valid : ∀ w, Acyclic (graph w)
  absent : ∀ w, ¬ graph w parent child

def Fits (q : Proposal W A) (w : W) : Prop :=
  Acyclic (Insert (q.graph w) q.parent q.child)

def Return (q : Proposal W A) (w : W) : Prop :=
  Reach (q.graph w) q.child q.parent

def Separates (q : Proposal W A) (w : W) : Prop :=
  Cut (q.graph w) q.child q.parent

def Clear (q : Proposal W A) (s : Scope W) : Prop :=
  ∀ w, s.admits w → Fits q w

def Blocked (q : Proposal W A) (s : Scope W) : Prop :=
  ∀ w, s.admits w → ¬ Fits q w

def Mixed (q : Proposal W A) (s : Scope W) : Prop :=
  (∃ w, s.admits w ∧ Fits q w) ∧ (∃ w, s.admits w ∧ ¬ Fits q w)

variable {q : Proposal W A} {s t : Scope W} {w : W}

theorem fits_iff : Fits q w ↔ ¬ Return q w := insert_iff (q.valid w)

theorem refuses_iff : ¬ Fits q w ↔ Return q w := by
  rw [fits_iff, Classical.not_not]

theorem fits_iff_cut : Fits q w ↔ Separates q w :=
  fits_iff.trans cut_iff.symm

theorem clear_iff_cuts : Clear q s ↔ ∀ i, s.admits i → Separates q i :=
  ⟨fun h i a => fits_iff_cut.mp (h i a), fun h i a => fits_iff_cut.mpr (h i a)⟩

theorem blocked_iff_paths : Blocked q s ↔ ∀ i, s.admits i → Return q i :=
  ⟨fun h i a => refuses_iff.mp (h i a), fun h i a => refuses_iff.mpr (h i a)⟩

theorem mixed_iff_receipts : Mixed q s ↔
    (∃ i, s.admits i ∧ Separates q i) ∧ (∃ j, s.admits j ∧ Return q j) := by
  unfold Mixed
  simp only [fits_iff_cut, show ∀ i, ¬ Separates q i ↔ Return q i from
    fun i => (not_congr (fits_iff_cut (q := q) (w := i))).symm.trans refuses_iff]

theorem clear_not_blocked (yes : Clear q s) (no : Blocked q s) : False := by
  obtain ⟨i, hi⟩ := s.live
  exact no i hi (yes i hi)

theorem mixed_iff_neither : Mixed q s ↔ ¬ Clear q s ∧ ¬ Blocked q s := by
  constructor
  · rintro ⟨⟨i, hi, pos⟩, ⟨j, hj, neg⟩⟩
    exact ⟨fun h => neg (h j hj), fun h => h i hi pos⟩
  · intro h
    constructor
    · apply Classical.byContradiction
      exact fun hn => h.2 (fun i hi pos => hn ⟨i, hi, pos⟩)
    · apply Classical.byContradiction
      exact fun hn => h.1 (fun j hj => Classical.byContradiction
        fun neg => hn ⟨j, hj, neg⟩)

inductive Verdict where
  | clear | blocked | mixed
  deriving DecidableEq, Repr

def Earned (q : Proposal W A) (s : Scope W) : Verdict → Prop
  | .clear => Clear q s
  | .blocked => Blocked q s
  | .mixed => Mixed q s

theorem exactly_one (q : Proposal W A) (s : Scope W) :
    ∃ v, Earned q s v ∧ ∀ u, Earned q s u → u = v := by
  by_cases y : Clear q s
  · refine ⟨.clear, y, ?_⟩
    intro u h
    cases u with
    | clear => rfl
    | blocked => exact (clear_not_blocked y h).elim
    | mixed => exact ((mixed_iff_neither.mp h).1 y).elim
  by_cases n : Blocked q s
  · refine ⟨.blocked, n, ?_⟩
    intro u h
    cases u with
    | clear => exact (y h).elim
    | blocked => rfl
    | mixed => exact ((mixed_iff_neither.mp h).2 n).elim
  refine ⟨.mixed, mixed_iff_neither.mpr ⟨y, n⟩, ?_⟩
  intro u h
  cases u with
  | clear => exact (y h).elim
  | blocked => exact (n h).elim
  | mixed => rfl

/-- A reference to oneself is harmless as text. This theorem concerns a strict edge. -/
theorem own_prerequisite (same : q.child = q.parent) (s : Scope W) : Blocked q s := by
  apply blocked_iff_paths.mpr
  intro i _
  unfold Return
  rw [same]
  exact .refl

def Within (s t : Scope W) : Prop := ∀ i, s.admits i → t.admits i

theorem narrow_clear (sub : Within s t) (h : Clear q t) : Clear q s :=
  fun i a => h i (sub i a)

theorem narrow_blocked (sub : Within s t) (h : Blocked q t) : Blocked q s :=
  fun i a => h i (sub i a)

theorem widen_mixed (sub : Within s t) (h : Mixed q s) : Mixed q t := by
  obtain ⟨⟨i, hi, a⟩, ⟨j, hj, b⟩⟩ := h
  exact ⟨⟨i, sub i hi, a⟩, ⟨j, sub j hj, b⟩⟩

def includeOne (s : Scope W) (w : W) : Scope W :=
  ⟨fun x => s.admits x ∨ x = w, w, Or.inr rfl⟩

theorem reopen_clear (sub : Within s t) (h : Clear q s) :
    Mixed q t ↔ ∃ i, t.admits i ∧ ¬ s.admits i ∧ Return q i := by
  obtain ⟨j, hj⟩ := s.live
  constructor
  · intro m
    obtain ⟨i, hi, neg⟩ := m.2
    exact ⟨i, hi, fun a => neg (h i a), refuses_iff.mp neg⟩
  · rintro ⟨i, hi, _, path⟩
    exact ⟨⟨j, sub j hj, h j hj⟩, ⟨i, hi, refuses_iff.mpr path⟩⟩

theorem reopen_blocked (sub : Within s t) (h : Blocked q s) :
    Mixed q t ↔ ∃ i, t.admits i ∧ ¬ s.admits i ∧ Separates q i := by
  obtain ⟨j, hj⟩ := s.live
  constructor
  · intro m
    obtain ⟨i, hi, pos⟩ := m.1
    exact ⟨i, hi, fun a => h i a pos, fits_iff_cut.mp pos⟩
  · rintro ⟨i, hi, _, cut⟩
    exact ⟨⟨i, hi, fits_iff_cut.mpr cut⟩, ⟨j, sub j hj, h j hj⟩⟩

/-- If widening reopens a settled question, some ONE newly admitted history
already suffices. This unit is a whole history, not one bit or one edge. -/
theorem one_witness_iff (sub : Within s t) (settled : Clear q s ∨ Blocked q s) :
    Mixed q t ↔ ∃ i, t.admits i ∧ ¬ s.admits i ∧ Mixed q (includeOne s i) := by
  constructor
  · intro m
    rcases settled with h | h
    · obtain ⟨i, hi, outside, path⟩ := (reopen_clear sub h).mp m
      exact ⟨i, hi, outside, (reopen_clear (fun _ a => Or.inl a) h).mpr
        ⟨i, Or.inr rfl, outside, path⟩⟩
    · obtain ⟨i, hi, outside, cut⟩ := (reopen_blocked sub h).mp m
      exact ⟨i, hi, outside, (reopen_blocked (fun _ a => Or.inl a) h).mpr
        ⟨i, Or.inr rfl, outside, cut⟩⟩
  · rintro ⟨i, hi, _, m⟩
    apply widen_mixed _ m
    rintro j (a | rfl)
    · exact sub j a
    · exact hi

end Peach151
