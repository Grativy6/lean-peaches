import CleanPeaches.Translation.Receipts
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases

/-! A visible blank consumes one shared erasure. A definite answer
costs one mark to each explanation that predicted the opposite.
With f possible mistakes, start with f+1 marks per eligible explanation.
The count measures how many contradictions would still be needed to rule it out. -/
namespace MissingReply
open CleanPeaches.CorpusReceipt

abbrev Model := Fin 3
abbrev Stock := Model → ℕ
abbrev Replies := List (Option Bool)
abbrev Test (Q : Type) := Q → Model → Bool

def resolved (s : Stock) := ∀ i j, 0 < s i → 0 < s j → i = j
def total (s : Stock) := s 0 + s 1 + s 2
def revise (s : Stock) (p : Model → Bool) (b : Bool) : Stock :=
  fun i => if p i = b then s i else s i - 1

variable {Q : Type} (ask : Test Q)

def allowed : List Q → Stock → ℕ → Replies → Model → Prop
  | [], s, _, [], i => 0 < s i
  | _::xs, s, e+1, none::ys, i => allowed xs s e ys i
  | x::xs, s, e, some b::ys, i => allowed xs (revise s (ask x) b) e ys i
  | _, _, _, _, _ => False

def exactOn (xs : List Q) (s : Stock) (e : ℕ) :=
  ∀ r i j, allowed ask xs s e r i → allowed ask xs s e r j → i = j

/-- No decoder behavior is required at impossible transcripts. -/
abbrev Story (xs : List Q) (s : Stock) (e : ℕ) :=
  {w : Replies × Model // allowed ask xs s e w.1 w.2}

theorem on_reachable (xs : List Q) (s : Stock) (e : ℕ) :
    Decodes (fun w : Story ask xs s e => w.val.1) (fun w => w.val.2) (fun _ => ()) ↔
      exactOn ask xs s e := by
  rw [decodes_iff]
  constructor
  · intro h r i j a b
    exact h ⟨(r,i),a⟩ ⟨(r,j),b⟩ rfl rfl
  · rintro h ⟨⟨r,i⟩,a⟩ ⟨⟨t,j⟩,b⟩ eq _
    change r = t at eq
    subst t
    exact h r i j a b

theorem fixed_empty (s : Stock) (e : ℕ) :
    exactOn ask [] s e ↔ resolved s := by
  constructor
  · intro h i j a b
    exact h [] i j (by simpa [allowed] using a) (by simpa [allowed] using b)
  · intro h r i j a b
    cases r with
    | nil => exact h i j (by simpa [allowed] using a) (by simpa [allowed] using b)
    | cons => simp [allowed] at a

theorem fixed_step (x : Q) (xs : List Q) (s : Stock) (e : ℕ) :
    exactOn ask (x::xs) s e ↔
      (0 < e → exactOn ask xs s (e-1)) ∧ ∀ b, exactOn ask xs (revise s (ask x) b) e := by
  constructor
  · intro h
    constructor
    · intro pos r i j a b
      cases e with
      | zero => omega
      | succ e => exact h (none::r) i j (by simpa [allowed] using a) (by simpa [allowed] using b)
    · intro b r i j a c
      exact h (some b::r) i j (by simpa [allowed] using a) (by simpa [allowed] using c)
  · rintro ⟨er,resp⟩ r i j a b
    cases r with
    | nil => simp [allowed] at a
    | cons t ts =>
      cases t with
      | some v => exact resp v ts i j (by simpa [allowed] using a) (by simpa [allowed] using b)
      | none =>
        cases e with
        | zero => simp [allowed] at a
        | succ e =>
          exact er (by omega) ts i j (by simpa [allowed] using a) (by simpa [allowed] using b)

end MissingReply
