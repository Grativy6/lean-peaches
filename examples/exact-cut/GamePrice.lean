import Marks

/-! One persistent missing key, followed by individually damaged replies.
We keep a separate budget for each fixed source story. A stock of f+1
means it takes f+1 contradictions to eliminate the story. -/
namespace OneLoss
open MissingReply

variable {Q : Type} [DecidableEq Q]

abbrev Budget (Q : Type) := Model → Option Q → ℕ

def start (Q : Type) (f : ℕ) : Budget Q := fun _ _ => f+1

def stored (ask : Test Q) (x : Q) (i : Model) (loss : Option Q) : Bool :=
  if loss = some x then false else ask x i

def reviseFile (ask : Test Q) (x : Q) (b : Bool) (s : Budget Q) : Budget Q :=
  fun i loss => if stored ask x i loss = b then s i loss else s i loss - 1

def known (s : Budget Q) :=
  ∀ i j loss loss', 0 < s i loss → 0 < s j loss' → i = j

/-- At most h further queries. A blank consumes one erasure.
The next address may depend on every previous reply. -/
def can (ask : Test Q) : ℕ → ℕ → Budget Q → Prop
  | 0, _, s => known s
  | h+1, e, s => known s ∨ ∃ x,
      (0 < e → can ask h (e-1) s) ∧
      ∀ b, can ask h e (reviseFile ask x b s)

variable {ask : Test Q} {s : Budget Q} {h e f : ℕ}

omit [DecidableEq Q] in
theorem projects (ok : known s) (l : Option Q) : resolved (fun i => s i l) :=
  fun i j => ok i j l l

/-- Fix one possible loss. Even this restricted subgame must work. -/
theorem projected (l : Option Q) (ok : can ask h e s) :
    let v := fun i => s i l
    resolved v ∨ total v + e ≤ h+1 := by
  induction h generalizing e s with
  | zero => exact Or.inl (projects ok l)
  | succ h ih =>
    rw [can] at ok
    by_cases done : resolved (fun i => s i l)
    · exact Or.inl done
    obtain ⟨x,blank,branch⟩ := ok.resolve_left (fun k => done (projects k l))
    right
    by_cases er : 0 < e
    · have step := (ih (blank er)).resolve_left done
      omega
    obtain ⟨b,spend,final⟩ := keeps done (fun i => stored ask x i l)
    have cont : resolved (revise (fun i => s i l) (fun i => stored ask x i l) b) ∨
        total (revise (fun i => s i l) (fun i => stored ask x i l) b) + e ≤ h+1 :=
      ih (branch b)
    rcases cont with finish|later
    · have := final finish
      omega
    omega

omit [DecidableEq Q] in
theorem unknown (Q : Type) (f : ℕ) : ¬known (start Q f) := by
  intro k
  exact (by decide : (0:Model) ≠ 1) (k 0 1 none none (Nat.succ_pos _) (Nat.succ_pos _))

/-- Whatever the first question, its value may already be absent
in all three possible files. No reply mistake or erasure is spent. -/
theorem price_lower (ok : can ask h e (start Q f)) : e + 3*f + 3 ≤ h := by
  cases h with
  | zero => exact (unknown Q f ok).elim
  | succ h =>
    rw [can] at ok
    obtain ⟨x,_,branch⟩ := ok.resolve_left (unknown Q f)
    have seen := projected (some x) (branch false)
    simp [resolved_iff,total,reviseFile,stored,start] at seen
    omega

#print axioms price_lower
end OneLoss
