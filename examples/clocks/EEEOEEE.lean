/-!
# EEEOEEE  ·  A six-E experiment
Chris Pang's proposed new name for science, 12 December 2026.

Run with Lean 4 alone
    lean --run EEEOEEE.lean

An E is one halving. An O can mean the ordinary odd update, or the
shortcut that includes its compulsory halving. Same seven letters.
The two conventions make different predictions, and both can be tested.
-/
namespace EEEOEEE

def phrase : List String :=
  ["Empirical", "Evidence", "Environment", "Of", "Established", "Experimental", "Evaluations"]

def swapped : List String :=
  ["Empirical", "Evaluation", "Environment", "Of", "Established", "Experimental", "Evidence"]

def letters (words : List String) := words.flatMap fun s => s.toList.take 1

def word := "EEEOEEE".toList

theorem initials : letters phrase = word := by decide +kernel

-- Changing the expansion need not change a single initial.
theorem two_readings : letters phrase = letters swapped ∧ phrase ≠ swapped := by decide +kernel

-- Both copies of EEE perform the very same operation on different inputs.
def threeE (x : Nat) := x/2/2/2
theorem same_operation (x : Nat) : threeE (8*x) = x := by unfold threeE; omega
theorem two_places : threeE 40 = 5 ∧ threeE 8 = 1 := by decide +kernel

theorem no_phantom_Es : word.count 'E' = 6 ∧ word.count 'O' = 1 ∧
    word.length = 7 ∧ word.reverse = word := by decide +kernel

def step (paired : Bool) (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else if paired then (3*n+1)/2 else 3*n+1

def follow (paired : Bool) (n : Nat) : List Char → Option Nat
  | [] => some n
  | c :: rest =>
    if c = (if n % 2 = 0 then 'E' else 'O')
    then follow paired (step paired n) rest
    else none

def trace (paired : Bool) (n : Nat) : Nat → List Nat
  | 0 => [n]
  | t+1 => n :: trace paired (step paired n) t

theorem both_clocks :
    follow false 40 word = some 2 ∧ follow true 40 word = some 1 ∧
    trace false 40 8 = [40,20,10,5,16,8,4,2,1] ∧
    trace true 40 7 = [40,20,10,5,8,4,2,1] := by decide +kernel

theorem the_middle (q : Nat) :
    step false (step false (step false (384*q+40))) = 48*q+5 ∧
    (48*q+5)%12 = 5 := by
  have half (n : Nat) : step false (2*n) = n := by
    unfold step
    split <;> omega
  rw [show 384*q+40 = 2*(2*(2*(48*q+5))) by omega, half, half, half]
  omega

private theorem readE (p : Bool) (n z : Nat) (w : List Char) :
    follow p n ('E'::w) = some z ↔ n%2=0 ∧ follow p (n/2) w=some z := by
  by_cases h : n%2=0 <;> simp [follow,step,h]

private theorem readO (p : Bool) (n z : Nat) (w : List Char) :
    follow p n ('O'::w) = some z ↔ n%2=1 ∧
      follow p (if p then (3*n+1)/2 else 3*n+1) w = some z := by
  by_cases h : n%2=0
  · simp [follow,h]
  simp [follow,step,show n%2=1 by omega]

private theorem law (p : Bool) (n z : Nat) :
    follow p n word = some z ↔ n%8=0 ∧ n/8%2=1 ∧
      3*(n/8)+1=(if p then 16 else 8)*z := by
  rw [show word=['E','E','E','O','E','E','E'] by decide +kernel,
    readE,readE,readE,readO,readE,readE,readE,follow,Option.some.injEq]
  cases p <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem ordinary (n z : Nat) :
    follow false n word = some z ↔ ∃ q, n=64*q+40 ∧ z=3*q+2 := by
  simp only [law, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h;exact ⟨n/64,by omega⟩
  rintro ⟨q,rfl,rfl⟩;omega

theorem shortcut (n z : Nat) :
    follow true n word = some z ↔ ∃ q, n=128*q+40 ∧ z=3*q+1 := by
  simp only [law, ↓reduceIte]
  constructor
  · intro h;exact ⟨n/128,by omega⟩
  rintro ⟨q,rfl,rfl⟩;omega

theorem marked (n z : Nat) :
    (follow true n word=some z ∧ n/8%12=5) ↔ ∃ q, n=384*q+40 ∧ z=9*q+1 := by
  rw [shortcut]
  constructor
  · rintro ⟨⟨q,a,b⟩,m⟩;exact ⟨q/3,by omega⟩
  rintro ⟨q,rfl,rfl⟩
  exact ⟨⟨3*q,by omega⟩,by omega⟩

theorem same_letters (n z : Nat) (ok : follow true n word=some z) :
    follow false n word=some (2*z) ∧ z≠2*z := by
  obtain ⟨q,rfl,rfl⟩ := (shortcut n z).mp ok
  exact ⟨(ordinary ..).mpr ⟨2*q,by omega⟩,by omega⟩

theorem missing_clock :
    ¬ ∃ decode : Nat → List Char → Nat,
        ∀ (p : Bool) (n z : Nat), follow p n word=some z → decode n word=z := by
  rintro ⟨decode,sound⟩
  have a := sound false 40 2 both_clocks.1
  have b := sound true 40 1 both_clocks.2.1
  omega

/-- An endpoint carries the clock in its residue modulo three.
The pair stores the shortcut flag and the original start. -/
def recover (z : Nat) : Option (Bool × Nat) :=
  if z%3=2 then some (false, 64*(z/3)+40)
  else if z%3=1 then some (true, 128*(z/3)+40)
  else none

theorem round_trip (p : Bool) (n z : Nat) :
    follow p n word = some z ↔ recover z = some (p,n) := by
  constructor
  · intro hit
    cases p with
    | false =>
      obtain ⟨q,rfl,rfl⟩ := (ordinary n z).mp hit
      unfold recover
      split
      · rw [show (3*q+2)/3=q by omega]
      · omega
    | true =>
      obtain ⟨q,rfl,rfl⟩ := (shortcut n z).mp hit
      unfold recover
      split
      · omega
      split
      · rw [show (3*q+1)/3=q by omega]
      · omega
  intro result
  unfold recover at result
  split at result
  · simp only [Option.some.injEq,Prod.mk.injEq] at result
    obtain ⟨rfl,rfl⟩ := result
    exact (ordinary ..).mpr ⟨z/3,rfl,by omega⟩
  split at result
  · simp only [Option.some.injEq,Prod.mk.injEq] at result
    obtain ⟨rfl,rfl⟩ := result
    exact (shortcut ..).mpr ⟨z/3,rfl,by omega⟩
  contradiction

/-- On the ordinary clock, both the middle and finish can be
5 modulo 12. The example with finish 137 is the fourth such case. -/
theorem two_marks (n z : Nat) :
    (follow false n word=some z ∧ n/8%12=5 ∧ z%12=5) ↔
      ∃ j, n=768*j+616 ∧ z=36*j+29 := by
  rw [ordinary]
  constructor
  · rintro ⟨⟨q,rfl,rfl⟩,left,right⟩
    exact ⟨q/12,by omega⟩
  rintro ⟨j,rfl,rfl⟩
  exact ⟨⟨12*j+9,by omega⟩,by omega,by omega⟩

theorem finish137 (p : Bool) (n : Nat) :
    follow p n word=some 137 ↔ p=false ∧ n=2920 := by
  rw [round_trip,show recover 137=some (false,2920) by decide +kernel,
    Option.some.injEq,Prod.mk.injEq]
  exact and_congr eq_comm eq_comm

theorem specimen :
    trace false 2920 7=[2920,1460,730,365,1096,548,274,137] ∧
    follow true 2920 word=none ∧ 365%12=5 ∧ 137%12=5 := by decide +kernel

def showFinish (z : Nat) : IO Unit := do
  match recover z with
  | none => IO.println s!"{z} cannot finish this seven-letter word on either clock."
  | some (paired,n) =>
    let name := if paired then "shortcut" else "ordinary"
    IO.println s!"Finish {z} determines the {name} clock and start {n}."
    IO.println s!"{trace paired n 7}"

end EEEOEEE

def main (args : List String) : IO UInt32 := do
  if let [a] := args then
    if let some z := a.toNat? then
      EEEOEEE.showFinish z
      return 0
  if !args.isEmpty then
    IO.eprintln "Usage  lean --run EEEOEEE.lean [finish]"
    return 2
  IO.println (String.intercalate " " EEEOEEE.phrase)
  IO.println "EEEOEEE"
  IO.println s!"E count = {EEEOEEE.word.count 'E'}   O count = {EEEOEEE.word.count 'O'}"
  IO.println s!"Ordinary, seven letters    {EEEOEEE.trace false 40 7}"
  IO.println s!"Shortcut, seven letters    {EEEOEEE.trace true 40 7}"
  IO.println "The shortcut packs 5 -> 16 -> 8 into the O."
  EEEOEEE.showFinish 137
  IO.println "365 and 137 both leave remainder 5 on division by 12."
  return 0
