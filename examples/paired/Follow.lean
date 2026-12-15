import CleanPeaches.Translation.Permits
import Mathlib.Tactic

/-! Two appearances of the same value. Which follows an edit?
The output of a procedure and the availability of its inputs are distinct. -/
namespace Peaches.Follow
open CleanPeaches CleanPeaches.CorpusReceipt

inductive Slot | live | saved | independent
  deriving DecidableEq, Repr, Fintype
open Slot

abbrev Row := Slot × Slot
abbrev Edit := {x : ℚ // 0 < x}

def follows (s : Slot) : Bool := decide (s = live)
def ancestry (s : Slot) : Bool := decide (s ≠ independent)
def origins (r : Row) := (ancestry r.1, ancestry r.2)
def offline (r : Row) := !follows r.1 && !follows r.2
def atValue (s : Slot) (x : ℚ) : ℚ := if follows s then x else 5
def output (r : Row) (x : Edit) : ℚ := 6 * atValue r.1 x.val / atValue r.2 x.val
def reading (r : Row) := (output r, origins r)

/-- Which slots are live matters to the net only through this three-way balance. -/
def balance (r : Row) : ℤ :=
  (if follows r.1 then 1 else 0) - (if follows r.2 then 1 else 0)

theorem form (r : Row) (x : Edit) :
    output r x = if balance r = 0 then 6 else
      if balance r = 1 then 6 * x.val / 5 else 30 / x.val := by
  have hx := x.property.ne'
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;>
    norm_num [output,atValue,balance,follows,hx]

theorem one_edit (x : Edit) (changed : x.val ≠ 5) (r s : Row) :
    output r x = output s x ↔ output r = output s := by
  constructor
  · intro same
    have e (a : Row) : balance a = -1 ∨ balance a = 0 ∨ balance a = 1 := by
      unfold balance
      split_ifs <;> decide
    have pos := x.property
    have neq : x.val^2 ≠ 25 := by
      have h : (x.val-5)*(x.val+5) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr changed) (by positivity)
      intro he
      apply h
      nlinarith
    rw [form,form] at same
    have eq : balance r = balance s := by
      rcases e r with h|h|h <;> rcases e s with g|g|g <;>
        norm_num [h,g] at same ⊢ <;> (field_simp at same; grind)
    funext u
    rw [form,form,eq]
  · exact fun eq => congrFun eq _

/-- Both paths have the same origin flags and the same numerical function
on every allowed input. Only the saved pair runs without the live source. -/
theorem same_reading : reading (saved,saved) = reading (live,live) := by
  refine Prod.ext ?_ ?_
  · change output _ = output _
    funext x
    rw [form,form]
    norm_num [balance,follows]
  · rfl

theorem replay_open :
    Layer.OpenAt reading (fun _ => ()) (fun r => offline r = true) (saved,saved) ∧
    ¬ Decodes reading (fun r => offline r = true) (fun _ => ()) := by
  exact Layer.that_does_not_follow same_reading rfl rfl (by decide)

/-- With exactly two slots the added offline answer resolves the one
remaining ambiguity. This finite claim need not hold on larger graphs. -/
theorem identify (r s : Row)
    (h : (balance r, origins r, offline r) = (balance s, origins s, offline s)) :
    r = s := by
  revert r s
  decide +kernel

/-- In this board independent constants and saved copies can be numerically
and operationally identical while provenance obligations differ. -/
theorem saved_vs_independent :
    output (saved,saved) = output (independent,independent) ∧
    offline (saved,saved) = offline (independent,independent) ∧
    origins (saved,saved) ≠ origins (independent,independent) := by
  exact ⟨rfl,rfl,by decide⟩

theorem sizes :
    (Finset.univ.image balance).card = 3 ∧
    (Finset.univ.image origins).card = 4 ∧
    (Finset.univ.image offline).card = 2 ∧
    (Finset.univ.image fun r => (balance r, origins r)).card = 8 ∧
    (Finset.univ.image fun r => (balance r, origins r, offline r)).card = 9 := by
  decide +kernel

open Lean in
run_cmd do
  let claims := [``form,``one_edit,``same_reading,``replay_open,``identify,
                 ``saved_vs_independent,``sizes]
  for c in claims do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"
  logInfo m!"{claims.length} named results checked."

end Peaches.Follow
