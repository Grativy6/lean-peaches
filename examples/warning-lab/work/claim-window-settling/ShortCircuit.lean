import Search

/- An unresolved child suffices for an unresolved parent. Evaluate the
   next child only if the previous one succeeded. The value is exactly
   the old checker, including the distinction between none and some 0. -/
namespace Window.Settling
open Window.Census

def join (x : Option ℕ) (f : Unit → Option ℕ) : Option ℕ :=
  match x with
  | none => none
  | some a =>
    match f () with
    | none => none
    | some b => some (a+b)

theorem join_eq (x : Option ℕ) (f : Unit → Option ℕ) :
    join x f = combine x (f ()) := by
  unfold join combine
  cases x <;> cases f () <;> rfl

def visit (k m B y : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0,a,r => check k m a r B y
  | f+1,a,r =>
    match check k m a r B y with
    | some c => some c
    | none => join (visit k m B y f (a+1) r)
        (fun _ => visit k m B y f (a+1) (r+Window.Samples.stride m a))

theorem visit_eq (k m B y f a r : ℕ) :
    visit k m B y f a r = tree k m B y f a r := by
  induction f generalizing a r with
  | zero => rfl
  | succ f ih =>
    rw [visit,tree]
    cases check k m a r B y <;> simp [join_eq,ih]

def takeRows (k B y : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | i+1 => join (takeRows k B y i) (fun _ => visit k k.log2 B y B 0 i)

def inspect (k B y : ℕ) := takeRows k B y (2^k.log2)

theorem inspect_eq (k B y : ℕ) : inspect k B y = forest k B y := by
  have h (i : ℕ) : takeRows k B y i = harvest k B y i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [takeRows,harvest,join_eq,ih]
      rw [visit_eq]
  exact h _

-- An earlier rejection costs less to discover. It is never a negative verdict.
def quickProbe (k y i : ℕ) : Option Verdict :=
  match inspect k (i+1) y with
  | some c => some (.steady (i+1) c)
  | none =>
    match (Encodable.decode i : Option Evidence) with
    | none => none
    | some w => if Test k y w then some (.growing w) else none

theorem quick_eq (k y i : ℕ) : quickProbe k y i = probe k y i := by
  rw [quickProbe,probe,inspect_eq]
  cases forest k (i+1) y <;> simp

def fastSeek (k y i : ℕ) (h : Ahead k y i) : Verdict :=
  match e : quickProbe k y i with
  | some v => v
  | none => fastSeek k y (i+1) (next_round k y i h ((quick_eq _ _ _).symm.trans e))
termination_by remaining k y i h
decreasing_by
  apply closer
  rwa [←quick_eq]

theorem fast_matches (k y i : ℕ) (h : Ahead k y i) : fastSeek k y i h = seek k y i h := by
  rw [fastSeek,seek]
  split
  · rename_i v e
    have same := (quick_eq _ _ _).symm.trans e
    split
    · rename_i w f
      exact Option.some.inj (same.symm.trans f)
    · rename_i f
      rw [same] at f
      contradiction
  · rename_i e
    have same := (quick_eq _ _ _).symm.trans e
    split
    · rename_i w f
      rw [same] at f
      contradiction
    · exact fast_matches k y (i+1) (next_round _ _ _ h same)
termination_by remaining k y i h
decreasing_by exact closer h (by assumption)

def rapid (k y : ℕ) (hk : 0<k) : Verdict :=
  fastSeek k y 0 (by unfold Ahead;simp only [Nat.zero_add];exact eventually_answers k y hk)

theorem rapid_eq (k y : ℕ) (hk : 0<k) : rapid k y hk = resolve k y hk :=
  fast_matches _ _ _ _

theorem rapid_sound (k y : ℕ) (hk : 0<k) : Valid k y (rapid k y hk) := by
  rw [rapid_eq]
  exact resolution _ _ _

end Window.Settling
