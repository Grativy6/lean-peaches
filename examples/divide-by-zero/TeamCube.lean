import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

/- Each position is labelled and may use any corner, including repeats.
   A column is present if at least one of its flags is true. The actual
   Lean dependency reports are compared with this model separately. -/
noncomputable section
namespace TeamCube

abbrev Address (n k : ℕ) := Fin n → Fin k → Bool
abbrev Word (d : ℕ) := Fin d → Bool
variable {n k : ℕ}

def flatten (n k : ℕ) : Address n k ≃ Word (n*k) :=
  (Equiv.curry (Fin n) (Fin k) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

theorem coordinate (a : Address n k) (p : Fin n × Fin k) :
    flatten n k a (finProdFinEquiv p) = a p.1 p.2 := by
  change a (finProdFinEquiv.symm (finProdFinEquiv p)).1
    (finProdFinEquiv.symm (finProdFinEquiv p)).2 = _
  rw [Equiv.symm_apply_apply]

def edge (a b : Address n k) : Prop := ∃! p : Fin n × Fin k, a p.1 p.2 ≠ b p.1 p.2
def cubeEdge {d : ℕ} (x y : Word d) : Prop := ∃! i, x i ≠ y i

theorem cube_iff (a b : Address n k) :
    edge a b ↔ cubeEdge (flatten n k a) (flatten n k b) := by
  apply finProdFinEquiv.existsUnique_congr
  intro p
  rw [coordinate, coordinate]

theorem all_addresses (n k : ℕ) : Fintype.card (Address n k) = 2^(n*k) := by
  rw [Fintype.card_congr (flatten n k)]
  simp [Word]

/-- Each vertex has exactly one distinct neighbor for each position. -/
def toggle {d : ℕ} (x : Word d) (i : Fin d) : Word d :=
  fun j => if j = i then !(x j) else x j

theorem toggle_at {d : ℕ} (x : Word d) (i : Fin d) : x i ≠ toggle x i i := by
  simp [toggle]

theorem edge_iff_toggle {d : ℕ} (x y : Word d) :
    cubeEdge x y ↔ ∃ i, toggle x i = y := by
  constructor
  · rintro ⟨i,hi,hu⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases e : j = i
    · subst j
      simp only [toggle]
      cases h : x i <;> cases g : y i <;> simp_all
    · exact (ite_eq_right e : toggle x i j = x j).trans
        (by_contra (fun h => e (hu j h)))
  · rintro ⟨i,rfl⟩
    refine ⟨i, toggle_at x i, ?_⟩
    intro j h
    by_contra e
    exact h (ite_eq_right e).symm

open scoped Classical in
theorem degree {d : ℕ} (x : Word d) :
    Fintype.card {y : Word d // cubeEdge x y} = d := by
  let f : Fin d → {y : Word d // cubeEdge x y} :=
    fun i => ⟨toggle x i, (edge_iff_toggle _ _).mpr ⟨i,rfl⟩⟩
  have hi : Function.Injective f := by
    intro i j h
    have ht : toggle x i i = toggle x j i := congrFun (congrArg Subtype.val h) i
    by_contra ne
    exact toggle_at x i (ht.trans (ite_eq_right ne)).symm
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨i,h⟩ := (edge_iff_toggle _ _).mp y.property
    exact ⟨i, Subtype.ext h⟩
  rw [Fintype.card_congr (Equiv.ofBijective _ ⟨hi,hs⟩).symm, Fintype.card_fin]

def column (a : Address n k) (j : Fin k) : Word n := fun i => a i j
def blank (n : ℕ) : Word n := fun _ => false
abbrev Holders (n : ℕ) := {v : Word n // v ≠ blank n}

theorem nonempty_iff (a : Address n k) (j : Fin k) :
    column a j ≠ blank n ↔ ∃ i, a i j = true := by
  constructor
  · intro h
    by_contra no
    exact h (funext (fun i => by
      change a i j = false
      cases e : a i j with
      | false => rfl
      | true => exact (no ⟨i,e⟩).elim))
  · rintro ⟨i,hi⟩ e
    have h : a i j = false := congrFun e i
    simp [hi] at h

theorem holder_count (n : ℕ) : Fintype.card (Holders n) = 2^n - 1 := by
  rw [Fintype.card_subtype_compl (fun v : Word n => v = blank n),
    Fintype.card_subtype_eq]
  simp [Word]

/-- The exact report s specifies which columns are nonempty. -/
abbrev Fibre (n : ℕ) {k : ℕ} (s : Finset (Fin k)) :=
  {a : Address n k // ∀ j, column a j ≠ blank n ↔ j ∈ s}

def holdersEquiv (n : ℕ) (s : Finset (Fin k)) : Fibre n s ≃ (↥s → Holders n) where
  toFun a j := ⟨column a.val j.val, (a.property j).mpr j.property⟩
  invFun g := ⟨fun i j => if h : j ∈ s then (g ⟨j,h⟩).val i else false, by
    intro j
    by_cases hj : j ∈ s
    · have e : (fun i => if h : j ∈ s then (g ⟨j,h⟩).val i else false) =
          (g ⟨j,hj⟩).val := by funext i; simp [hj]
      exact iff_of_true (fun bad => (g ⟨j,hj⟩).property (e.symm.trans bad)) hj
    · refine iff_of_false (fun h => h ?_) hj
      funext i
      simp [column, blank, hj]⟩
  left_inv a := by
    apply Subtype.ext
    funext i j
    by_cases hj : j ∈ s
    · simp [column, hj]
    · have e : column a.val j = blank n := by
        by_contra ne
        exact hj ((a.property j).mp ne)
      simpa [column,blank,hj] using (congrFun e i).symm
  right_inv g := by
    funext j
    apply Subtype.ext
    funext i
    simp [column, j.property]

open scoped Classical in
theorem exact_report_count (n : ℕ) (s : Finset (Fin k)) :
    Fintype.card (Fibre n s) = (2^n - 1)^s.card := by
  rw [Fintype.card_congr (holdersEquiv n s), Fintype.card_fun, Fintype.card_coe, holder_count]

open scoped Classical in
theorem full_report_count (n k : ℕ) :
    Fintype.card (Fibre n (Finset.univ : Finset (Fin k))) = (2^n-1)^k := by
  rw [exact_report_count, Finset.card_univ, Fintype.card_fin]

open scoped Classical in
theorem three_proofs :
    Fintype.card (Address 3 3) = 512 ∧
    Fintype.card (Fibre 3 (Finset.univ : Finset (Fin 3))) = 343 := by
  rw [all_addresses, full_report_count]
  norm_num

theorem nine_dimensions : ∃ f : Address 3 3 ≃ Word 9, ∀ a b, edge a b ↔ cubeEdge (f a) (f b) :=
  ⟨flatten 3 3, cube_iff⟩

end TeamCube
