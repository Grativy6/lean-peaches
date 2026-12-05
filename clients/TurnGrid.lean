/-! Integer certificate for the intermediate cutoff bands. The proof that each
integer bounds a sum of actual Möbius-weighted fractional parts is in GridCover.
No Möbius table is trusted by this calculation. -/
namespace CleanPeaches.TurnGrid

def mask (k : Nat) : Bool := k%4 != 0 && k%9 != 0 && k%25 != 0

def countPiece (n : Nat) : Nat :=
  n+n/36+n/100+n/225-(n/4+n/9+n/25+n/900)
def count (n : Nat) : Nat := (n/900)*576 + countPiece (n%900)

def left (u i : Nat) : Nat := i*u/256
def height (t u i : Nat) : Nat :=
  let l := left u i
  let h := left u (i+1)
  1024 + min 1024 ((1024*u+l)/(l+1) - 1024*(t/h))

def binUnits (t u i : Nat) : Nat :=
  (count (left u (i+1)) - count (left u i)) * height t u i

def tally (t u : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally t u n + binUnits t u n

def last (t : Nat) := t + max 1 (t/64)
def pass : Nat → Nat → Bool
  | 0, t => decide (3944196 ≤ t)
  | fuel+1,t => if 3944196 ≤ t then true else
      decide (tally t (last t) 256 ≤ 1024*t) && pass fuel (last t+1)

end CleanPeaches.TurnGrid
