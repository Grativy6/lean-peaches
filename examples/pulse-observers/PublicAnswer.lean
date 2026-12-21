import Menus

/- "Protected" is a property of a specified released observation in this
   deterministic model. It does not grant permission to collect it. -/
noncomputable section
namespace PublicAnswer
open Five ProbeTree Skip FixedList

def answer (m : Mask) (j : Bool) : Option Bool :=
  if m.no15 || m.no16 then none else some j

def redacted : Cell → Option Bool
  | .small => some false
  | .big => some true
  | _ => none

theorem answer_eq (m : Mask) (j : Bool) : redacted (cell m j) = answer m j := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> cases j <;> rfl

theorem when_off {m : Mask} (h : m ≠ normal) (j : Bool) : answer m j = none := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> simp [answer,normal] at *

theorem stable_answer : stable answer := by
  intro m p
  rw [when_off p,when_off p]

/-- A fixed schedule can give the authorized answer without releasing
    which of the skipped cases occurred. -/
def held : ProbeTree.Tree (Option Bool) :=
  relabel (fun l => redacted (Menus.fromSource l)) (compile Menus.sourceMenu)

theorem fixed_works : checks answer Menus.sourceMenu (fun l => redacted (Menus.fromSource l)) := by
  intro m j x h
  obtain ⟨_,valid,_,_,eq,_⟩ := Menus.rows (within h)
  refine ⟨valid,by linarith only [Menus.prices.2.1,bank_floor m],?_⟩
  have same (c : Cell) :
      redacted (if c = .both then Cell.sixteen else c) = redacted c := by cases c <;> rfl
  change redacted (Menus.fromSource _) = _
  rw [eq,same,answer_eq]

theorem held_works : certified answer held := adapt fixed_works

theorem constant_bill (x : ℝ) : fees held x = 0.625084 := by
  rw [held,map_fees,compile_cost,Menus.prices.2.1]

theorem tape (ps : List Test) (x : ℝ) : trail (compile ps) x = bits ps x := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [compile,trail,ProbeTree.next,map_trail,ih,bits,List.map_cons]
    cases bit a x <;> rfl

theorem fixed_length (x : ℝ) : (trail held x).length = 3 := by
  rw [held,map_trail,tape,bits,List.length_map]
  rfl

theorem trace_at {x : ℝ} {m : Mask} {j : Bool} (h : run m j x) :
    (eval held x,fees held x,(trail held x).length) = (answer m j,0.625084,3) :=
  by rw [constant_bill,fixed_length,(held_works m j x h).2.2]

variable {α : Type}

def anonymous (q : Mask → Bool → α) :=
  ∀ m n, m ≠ normal → n ≠ normal → ∀ j, q m j = q n j

/-- The three-value answer is the finest affordable result that forgets
    the identity of the skip on skipped runs. -/
theorem most_informative (q : Mask → Bool → α) :
    ((∃ t,certified q t) ∧ anonymous q) ↔
      ∃ f : Option Bool → α, ∀ m j, f (answer m j) = q m j := by
  constructor
  · rw [Branching.classification]
    rintro ⟨st,secret⟩
    let f : Option Bool → α := fun
      | none => q only15 false
      | some j => q normal j
    refine ⟨f,fun m j => ?_⟩
    by_cases same : m = normal
    · subst m
      rfl
    rw [when_off same]
    change q only15 false = q m j
    have p : only15 ≠ normal := by simp [only15,normal]
    have w := secret only15 m p same false
    cases j
    · exact w
    · exact w.trans (st m same)
  · rintro ⟨f,eq⟩
    constructor
    · have k := relabeled held_works f
      have g : (fun m j => f (answer m j)) = q := funext fun m => funext fun j => eq m j
      exact ⟨_,g ▸ k⟩
    · intro m n a b j
      rw [← eq m j,← eq n j,when_off a,when_off b]

/-- To conceal even the fact of a skip, hold the source fixed and
    require invariance between the normal and skipped cases. -/
theorem hide_one {q : Mask → Bool → α} {t : ProbeTree.Tree α} (p : certified q t)
    {m : Mask} (skip : m ≠ normal) (hidden : ∀ j, q normal j = q m j) :
    q normal false = q normal true :=
  (hidden false).trans ((necessary p m skip).trans (hidden true).symm)

theorem hide_everything {q : Mask → Bool → α} {t : ProbeTree.Tree α} (p : certified q t)
    (hidden : ∀ m j, q normal j = q m j) : ∀ m j, q m j = q normal false := by
  have e := hide_one p (m:=only15) (by simp [only15,normal]) (hidden only15)
  intro m j
  rw [← hidden m j]
  cases j
  · rfl
  · exact e.symm

end PublicAnswer
