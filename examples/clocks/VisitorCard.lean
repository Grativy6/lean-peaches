/-! Lean 4 alone. Use two lengths and the low trits.
  lean --run VisitorCard.lean
  lean --run VisitorCard.lean 7 2 9 12301
  lean --run VisitorCard.lean 7 2 10 51667 double
Inputs are two climb lengths, surplus, remainder modulo 3^surplus
and optionally the second peak's exit. Scope and proof in README.md. -/
namespace VisitorCard

def search (z d cost gain : Nat) : Nat → Bool
  | 0 => decide (cost < gain)
  | h+1 => decide (cost < gain) ||
    (z%3 != 0 && cost*2^d < gain*3^d && d != 0 &&
      ((z%3 == 2 && search ((2*z-1)/3) (d-1) (2*cost) (3*gain) h) ||
      search (2*z) d (2*cost) gain h))

def early (d t : Nat) :=
  let u := t+3^d*(1-t%2)
  let z := if u%2=0 then u/2 else (3*u+1)/2
  search z (d+1) 3 2 16 || search (3*t+2) (d+1) 6 2 16

def special (r s t : Nat) := decide (
  (r=4 ∧ 2≤s ∧ t%19683=10456) ∨
  (r=5 ∧ 2≤s ∧ t%19683∈[14454,16530,19221]) ∨
  (r=5 ∧ 3≤s ∧ t%19683=12301) ∨
  (r=7 ∧ 2≤s ∧ t%19683=12301))

/-- An absent result is the one case in which the peak flag matters. -/
def partialAnswer (r s d t : Nat) : Option Bool :=
  if early d t || r+s == 3 then some true
  else if r+s ≤ 6 ∨ r ≤ 3 ∨ 9≤d ∧ special r s t=true then none
  else some false

def second (t : Nat) := decide (t∈[34137,36213,49822,51667,58587])

def report (r s d t : Nat) (flag : Option Bool) : IO UInt32 := do
  if r<2 || s<1 || d>10 then
    IO.eprintln "Expected first length at least 2, second at least 1, and 0 to 10 extra odd moves."
    return 2
  if t≥3^d then
    IO.eprintln s!"The remainder must be smaller than {3^d}."
    return 2
  let clock := 2*(r+s+1)
  let prefixText := s!"{r} then {s}, allowance {d}, remainder {t}. Through tick {clock}"
  match partialAnswer r s d t with
  | some true => IO.println s!"{prefixText}   Yes. No exit flag needed."
  | some false => IO.println s!"{prefixText}   No. No exit flag needed."
  | none =>
    match flag with
    | none => IO.println s!"{prefixText}   Open. Can the second peak be halved twice?"
    | some false => IO.println s!"{prefixText}   No. The supplied peak halves only once."
    | some true =>
      IO.println s!"{prefixText}   Yes. The supplied peak halves twice."
      if r≥4 && r+s≥7 && d≥9 && special r s t then
        IO.println s!"  One visitor at allowance 9. Its clock reads {clock+23}."
        if d=9 then
          IO.println "  A tenth trit would settle whether allowance 10 buys a second visitor."
        else if second t then
          IO.println s!"  A second visitor at allowance 10. Its clock reads {clock+25}."
        else
          IO.println "  The same visitor is still alone at allowance 10."
  return 0

end VisitorCard

def main (args : List String) : IO UInt32 := do
  IO.println "Smaller positive visitors by the first halving after two climbs. Later meetings remain open."
  if args.isEmpty then
    for (d,t,b) in [(8,5740,none),(9,12301,none),(9,12301,some true),
                    (10,12301,some true),(10,31984,some true),(10,51667,some true)] do
      let code ← VisitorCard.report 7 2 d t b
      if code != 0 then return code
    return 0
  if let a::b::c::e::rest := args then
    if let (some r,some s,some d,some t) := (a.toNat?,b.toNat?,c.toNat?,e.toNat?) then
      match rest with
      | [] => return ← VisitorCard.report r s d t none
      | ["single"] => return ← VisitorCard.report r s d t (some false)
      | ["double"] => return ← VisitorCard.report r s d t (some true)
      | _ => pure ()
  IO.eprintln "Usage  lean --run VisitorCard.lean r s allowance remainder [single|double]"
  return 2
