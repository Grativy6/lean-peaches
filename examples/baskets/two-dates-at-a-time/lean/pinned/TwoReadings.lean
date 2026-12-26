import Lean.Data.Json

/-!
Three separate objects travel here: replies, answer-bearing dependencies
and a claim about a second matching check. The footprints and the boundary
are inputs. This file does not certify how anyone obtained those inputs.
-/
namespace TwoReadings

def majority (hint a b : Bool) := (hint && a) || (hint && b) || (a && b)

theorem equal_notes (h a : Bool) : majority h a a = a := by
  cases h <;> cases a <;> rfl

theorem split_notes (h a b : Bool) (different : a ≠ b) :
    majority h a b = h := by
  cases h <;> cases a <;> cases b <;> first | rfl | contradiction

/-- A test can choose the next input using previous replies. -/
inductive Test (Input Output : Type) where
  | stop
  | ask (i : Input) (next : Output → Test Input Output)

variable {I O : Type}

def transcript (t : Test I O) (rule : I → O) : List O :=
  match t with
  | .stop => []
  | .ask i next => rule i :: transcript (next (rule i)) rule

theorem same_transcript (t : Test I O) (f g : I → O) (same : ∀ i, f i = g i) :
    transcript t f = transcript t g := by
  rw [show f = g from funext same]

/-- X/X and X/Y can have identical delivered behaviour. No decoder of the
    replies alone can decide whether the original labels coincide on both. -/
theorem hidden_source (t : Test I O) (f g : I → O) (same : ∀ i, f i = g i) :
    ¬ ∃ decode : List O → Bool,
      decode (transcript t f) = true ∧ decode (transcript t g) = false := by
  rintro ⟨d, hx, hy⟩
  rw [same_transcript t f g same, hy] at hx
  contradiction

/-- All visited nodes count, including visible drafts beyond which a trail ends. -/
structure Trail where
  seen : List Nat
  closed : Bool

inductive Origin where
  | distinct | shared | unresolved
  deriving DecidableEq

inductive Result where
  | yes | no | unresolved
  deriving DecidableEq

def overlap (a b : Trail) : Origin :=
  if a.seen.any (fun x => b.seen.contains x) then .shared
  else if a.closed && b.closed then .distinct else .unresolved

def second (agree : Bool) (origin : Origin) : Result :=
  if agree then
    match origin with
    | .distinct => .yes
    | .shared => .no
    | .unresolved => .unresolved
  else .no

theorem shared_node (a b : Trail) (x : Nat) (ha : x ∈ a.seen) (hb : x ∈ b.seen) :
    overlap a b = .shared := by
  have h : a.seen.any (fun y => b.seen.contains y) = true :=
    List.any_eq_true.mpr ⟨x, ha, by simpa using hb⟩
  rw [overlap, ite_eq_left h]

theorem ledger_echo (a b : Trail) (x : Nat) (ha : x ∈ a.seen) (hb : x ∈ b.seen)
    (agree : Bool) : second agree (overlap a b) = .no := by
  rw [shared_node a b x ha hb]
  cases agree <;> rfl

theorem earns_yes (m : Bool) (o : Origin) :
    second m o = .yes ↔ m = true ∧ o = .distinct := by
  cases m <;> cases o <;> decide

theorem missing_link : second true .unresolved = .unresolved := rfl

theorem no_translation :
    ¬ ∃ d : Bool → Result, ∀ m o, d m = second m o := by
  rintro ⟨d, h⟩
  have bad := (h true .distinct).symm.trans (h true .shared)
  contradiction

/-- Even restricted to agreeing reports, an extra yes/no label cannot
    distinguish all three results. A decoder has only two return values. -/
theorem one_bit_short :
    ¬ ∃ (send : Origin → Bool) (read : Bool → Result),
      ∀ o, read (send o) = second true o := by
  rintro ⟨send, readBack, h⟩
  have a := h .distinct
  have b := h .shared
  have c := h .unresolved
  cases hd : send .distinct <;> cases hs : send .shared <;>
    cases hu : send .unresolved <;> simp [hd, hs, hu, second] at a b c <;>
    first | exact Result.noConfusion (a.symm.trans b)
          | exact Result.noConfusion (a.symm.trans c)
          | exact Result.noConfusion (b.symm.trans c)

/-- The source labels 1 and 2 refer to declared calculations.
    Labels 3, 4, 5 and 6 denote reports A, B, a ledger and a missing link. -/
def samples : List (String × Bool × Trail × Trail) :=
  [("fresh", true, ⟨[3,1], true⟩, ⟨[4,2], true⟩),
   ("dissent", false, ⟨[3,1], true⟩, ⟨[4,2], true⟩),
   ("copy", true, ⟨[3,1], true⟩, ⟨[4,5,3,1], true⟩),
   ("missing", true, ⟨[3,1], true⟩, ⟨[4,6], false⟩)]

theorem sample_results :
    samples.map (fun (_, m, a, b) => second m (overlap a b)) =
      [.yes, .no, .no, .unresolved] := by decide

open Lean in
def row (sample : String × Bool × Trail × Trail) : Json :=
  let (key, m, a, b) := sample
  let o := overlap a b
  let source := match o with
    | .distinct => "distinct" | .shared => "shared" | .unresolved => "open"
  let answer := match second m o with
    | .yes => "yes" | .no => "no" | .unresolved => "open"
  Json.mkObj [("id", toJson key), ("reading", toJson "Is 17 prime?"),
    ("answers", Json.mkObj [("match", toJson (if m then "yes" else "no")),
      ("overlap", toJson source),
      ("route", toJson ((if m then "match-" else "split-") ++ source)),
      ("second", toJson answer)])]

end TwoReadings

open Lean TwoReadings in
def main : IO Unit :=
  IO.println (Json.mkObj [("questions", toJson ["match", "overlap", "route", "second"]),
    ("states", toJson (samples.map row))]).compress
