import Independent
import Mathlib.Logic.Relation

/-! A menu can tie the choices on arbitrarily many items. Keep the
largest possible input consistent with the old closed answers. -/
namespace RingLab.Visit
open Set RingLab.Independent
variable {α ι σ : Type*}

structure Menu (α ι σ : Type*) where
  gives : σ → α → ι → Prop
  output : σ → Receiver ι

variable (M : Menu α ι σ)

def delivered (A : Set α) (s : σ) : Set ι :=
  {i | ∃ a ∈ A, M.gives s a i}

def report (A : Set α) (s : σ) := (M.output s).close (delivered M A s)

def possible (A : Set α) := {a | ∀ s i, M.gives s a i → i ∈ report M A s}

theorem include_raw (A : Set α) : A ⊆ possible M A := by
  intro a ha s i h
  exact (M.output s).extend _ (show i ∈ delivered M A s from ⟨a,ha,h⟩)

theorem read (A : Set α) : report M (possible M A) = report M A := by
  funext s
  apply Subset.antisymm
  · have h : delivered M (possible M A) s ⊆ report M A s := by
      rintro i ⟨a,ha,h⟩
      exact ha s i h
    exact ((M.output s).mono h).trans ((M.output s).twice _).le
  · apply (M.output s).mono
    rintro i ⟨a,ha,h⟩
    exact ⟨a,include_raw M A ha,h⟩

theorem exact (A B : Set α) :
    report M A = report M B ↔ possible M A = possible M B := by
  constructor
  · intro eq
    rw [possible,possible,eq]
  · intro eq
    rw [←read M A,eq,read M B]

theorem maximal {A B : Set α} (h : report M A = report M B) :
    B ⊆ possible M A := by
  rw [(exact M A B).mp h]
  exact include_raw M B

theorem delivered_union (A B : Set α) (s : σ) :
    delivered M (A∪B) s = delivered M A s ∪ delivered M B s := by
  ext i
  constructor
  · rintro ⟨a,h|h,out⟩
    · exact Or.inl ⟨a,h,out⟩
    · exact Or.inr ⟨a,h,out⟩
  · rintro (⟨a,h,out⟩|⟨a,h,out⟩)
    · exact ⟨a,Or.inl h,out⟩
    · exact ⟨a,Or.inr h,out⟩

theorem union_rule (A B : Set α) (s : σ) :
    report M (A∪B) s = (M.output s).close (report M A s ∪ report M B s) := by
  unfold report
  rw [delivered_union,pooled]

theorem merge (A B : Set α) :
    possible M (possible M A ∪ possible M B) = possible M (A∪B) := by
  apply (exact M ..).mp
  funext s
  rw [union_rule,read,read,union_rule]

#print axioms include_raw
#print axioms read
#print axioms exact
#print axioms maximal
#print axioms delivered_union
#print axioms union_rule
#print axioms merge

/-! Read an ordered return path in increasing tick order. The decisions
at each head are tied, with no limit on changes between successive heads.
All statements apply for each fixed set of ignored turn names. -/
open Relation
abbrev Legs (ω : Type*) := Nat → Nat → ω → Prop
variable {ω : Type*} (G : Legs ω) (root : Nat)

def edge (f : Nat → ω) (i j : Nat) := i<j ∧ G i j (f j)

def must (v : Nat) : Prop :=
  v=root ∨ ∀ a : ω, ∃ i : Nat, ∃ _ : i<v, G i v a ∧ must i
termination_by v
decreasing_by assumption

theorem guaranteed (f : Nat → ω) {v : Nat} (h : must G root v) :
    ReflTransGen (edge G f) root v := by
  rw [must] at h
  rcases h with rfl|step
  · exact .refl
  obtain ⟨i,lt,leg,previous⟩ := step (f v)
  exact .tail (guaranteed f previous) ⟨lt,leg⟩
termination_by v
decreasing_by assumption

variable [Nonempty ω]

/-- One assignment simultaneously minimizes reachability to all heads. -/
theorem smallest :
    ∃ f : Nat → ω, ∀ v, ReflTransGen (edge G f) root v ↔ must G root v := by
  classical
  have choose (v : Nat) :
      ∃ a, ∀ i, i<v → G i v a → must G root i → must G root v := by
    by_cases h : must G root v
    · exact ⟨Classical.arbitrary ω,fun _ _ _ _ => h⟩
    by_contra no
    apply h
    rw [must]
    right
    intro a
    by_contra fail
    exact no ⟨a,fun i lt leg old => (fail ⟨i,lt,leg,old⟩).elim⟩
  let f := fun v => Classical.choose (choose v)
  refine ⟨f,?_⟩
  intro v
  refine ⟨?_,guaranteed G root f⟩
  intro path
  induction path with
  | refl => rw [must]; exact Or.inl rfl
  | @tail i j _ step prev =>
    exact Classical.choose_spec (choose j) i step.1 step.2 prev

theorem read_all (v : Nat) :
    (∀ f, ReflTransGen (edge G f) root v) ↔ must G root v := by
  constructor
  · intro h
    obtain ⟨f,ok⟩ := smallest G root
    exact (ok v).mp (h f)
  exact fun h f => guaranteed G root f h

/-- To test a possible supplier at a named visit, force only the last
choice. Earlier visits still minimize the set of usable predecessors. -/
theorem last_choice (v : Nat) (a : ω) :
    (∀ f : Nat → ω, f v = a → ReflTransGen (edge G f) root v) ↔
      v=root ∨ ∃ i, i<v ∧ G i v a ∧ must G root i := by
  classical
  constructor
  · intro h
    obtain ⟨g,ok⟩ := smallest G root
    let f := fun j => if j=v then a else g j
    have path := h f (by simp [f])
    rcases path.cases_tail with eq|⟨i,old,lt,leg⟩
    · exact Or.inl eq
    right
    have same {j : Nat} (p : ReflTransGen (edge G f) root j) (jv : j<v) :
        ReflTransGen (edge G g) root j := by
      induction p with
      | refl => exact .refl
      | @tail k l _ step prev =>
        exact .tail (prev (Nat.lt_trans step.1 jv))
          ⟨step.1,by simpa [f,jv.ne] using step.2⟩
    exact ⟨i,lt,by simpa [f] using leg,(ok i).mp (same old lt)⟩
  · rintro (rfl|⟨i,lt,leg,prev⟩) f eq
    · exact .refl
    · exact .tail (guaranteed G root f prev) ⟨lt,by rw [eq];exact leg⟩

#print axioms guaranteed
#print axioms smallest
#print axioms read_all
#print axioms last_choice
end RingLab.Visit
