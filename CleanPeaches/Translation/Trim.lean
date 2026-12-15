module
public import CleanPeaches.Translation.Continuation
import Mathlib.Tactic

/-! Reduce a list in any order. No ordering on endpoints or answers is
required. When several witnesses are interchangeable their names can differ. -/
@[expose] public section
namespace CleanPeaches.Continuation
open FirstDifferent

variable {P A : Type*} (d : Travel P)

/-- The retained row is the only witness for at least one local test. -/
def Needed (xs : List (Row P A)) (x : Row P A) : Prop :=
  ∃ e, some x.label ≠ e ∧ ∀ y ∈ xs,
    charge d x.stop y ≤ x.paid → some y.label ≠ e → y = x

def Tight (xs : List (Row P A)) := xs.Nodup ∧ ∀ x ∈ xs, Needed d xs x

variable [DecidableEq A]

/-- A matching answer, or two different answers already in reach. -/
def dropTest (xs : List (Row P A)) (x : Row P A) : Bool :=
  xs.any fun y => decide (charge d x.stop y ≤ x.paid) &&
    (y.label == x.label || xs.any fun z =>
      decide (charge d x.stop z ≤ x.paid) && z.label != y.label)

theorem drop_iff (xs : List (Row P A)) (x : Row P A) :
    dropTest d xs x ↔ Covered d xs x := by
  simp only [dropTest,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq,bne_iff_ne]
  constructor
  · rintro ⟨y,hy,le,hit⟩ e ne
    by_cases keep : some y.label = e
    · rcases hit with eq|⟨z,hz,c,diff⟩
      · exact False.elim (ne (eq ▸ keep))
      · exact ⟨z,hz,c,fun he => diff (Option.some.inj (he.trans keep.symm))⟩
    exact ⟨y,hy,le,keep⟩
  · intro h
    obtain ⟨y,hy,le,_⟩ := h none (by simp)
    refine ⟨y,hy,le,or_iff_not_imp_left.mpr ?_⟩
    intro diff
    obtain ⟨z,hz,c,ne⟩ := h (some y.label) (by simpa using Ne.symm diff)
    exact ⟨z,hz,c,fun he => ne (congrArg some he)⟩

def pass : List (Row P A) → List (Row P A) → List (Row P A)
  | [], acc => acc
  | x :: xs, acc =>
      if dropTest d (xs ++ acc) x then pass xs acc else pass xs (x :: acc)

def trim (xs : List (Row P A)) := pass d xs []

private theorem pass_spec (xs acc : List (Row P A)) (noDup : acc.Nodup) :
    let out := pass d xs acc
    out ⊆ xs ++ acc ∧ Covers d (xs ++ acc) out ∧ out.Nodup ∧
    ∀ x ∈ out, x ∈ acc ∨ Needed d out x := by
  dsimp only
  induction xs generalizing acc with
  | nil =>
    simp only [pass,List.nil_append]
    exact ⟨List.Subset.refl _,covers_of_subset d (List.Subset.refl _),noDup,
      fun _ hx => Or.inl hx⟩
  | cons x xs ih =>
    rw [pass]
    split
    next h =>
      obtain ⟨sub,cover,distinct,used⟩ := ih acc noDup
      refine ⟨fun a ha => List.mem_cons_of_mem x (sub ha),?_,distinct,used⟩
      apply covers_trans d _ cover
      intro a ha
      rcases List.mem_cons.mp ha with rfl|here
      · exact (drop_iff ..).mp h
      · exact covers_of_subset d (List.Subset.refl _) a here
    next h =>
      have essential := mt (drop_iff d (xs ++ acc) x).mpr h
      unfold Covered has at essential
      push Not at essential
      obtain ⟨e,ne,alone⟩ := essential
      have fresh : x ∉ acc := fun mem =>
        ne (alone x (List.mem_append_right _ mem) (by simp [charge,d.stay]))
      obtain ⟨sub,cover,distinct,used⟩ := ih (x::acc) (List.nodup_cons.mpr ⟨fresh,noDup⟩)
      have swap (a : Row P A) : a ∈ xs ++ x :: acc ↔ a ∈ (x :: xs) ++ acc := by
        simp only [List.mem_append,List.mem_cons]
        tauto
      refine ⟨fun a ha => (swap a).mp (sub ha),fun a ha => cover a ((swap a).mpr ha),
        distinct,?_⟩
      intro a ha
      rcases used a ha with mem|essential
      · rcases List.mem_cons.mp mem with rfl|old
        · refine Or.inr ⟨e,ne,?_⟩
          intro y hy le he
          rcases List.mem_cons.mp ((swap _).mp (sub hy)) with eq|other
          · exact eq
          · exact False.elim (he (alone y other le))
        exact Or.inl old
      exact Or.inr essential

theorem trimmed (xs : List (Row P A)) :
    trim d xs ⊆ xs ∧ Same d xs (trim d xs) ∧ Tight d (trim d xs) := by
  have r := pass_spec d xs [] (by simp)
  simp only [List.append_nil,List.not_mem_nil,false_or] at r
  exact ⟨r.1,(local_iff ..).mpr ⟨r.2.1,covers_of_subset d r.1⟩,r.2.2⟩

end CleanPeaches.Continuation
