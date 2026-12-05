import clients.ResiduePrice

/-! The signed period mean and a certified error coefficient for a weighted tail.
The proof of each operation is in SignedTail. The arithmetic uses stock Lean. -/

namespace CleanPeaches.Turn

abbrev Weights := List (Nat × Rat)

structure Price where
  mean : Rat
  spread : Rat
  deriving Repr, DecidableEq

def Price.add (x y : Price) : Price := ⟨x.mean+y.mean,x.spread+y.spread⟩
def Price.scale (c : Rat) (x : Price) : Price := ⟨c*x.mean,(max c (-c))*x.spread⟩
def Price.sub (x y : Price) : Price := x.add (y.scale (-1))

def pairPrice (d j : Nat) : Price :=
  let m := ResiduePairMoment.meanSquare d j
  ⟨m,(d.lcm j)*m⟩

/-- Mean square of 1 minus one residue. Its period is the label itself. -/
def anchorPrice (d : Nat) : Price :=
  let m := (2*(d : Rat)^2-9*d+13)/6
  ⟨m,d*m⟩

def weightSum : Weights → Rat
  | [] => 0
  | (_,c)::rest => c + weightSum rest

def pairPart (a b : Nat) : Weights → Price
  | [] => ⟨0,0⟩
  | (d,c)::rest => (((pairPrice d a).sub (pairPrice d b)).scale c).add (pairPart a b rest)

/-- The two shared anchor terms occur once, weighted by the total coefficient.
The remaining terms each use only two labels' least common multiple. -/
def price (a b : Nat) (weights : Weights) : Price :=
  let common := ((anchorPrice b).sub (anchorPrice a)).scale (weightSum weights)
  (common.add (pairPart a b weights)).scale (1/2)

def residue (d k : Nat) : Rat := (k%d : Nat)
def turn (a b k : Nat) : Rat := residue a k - residue b k

def errorAt (k : Nat) : Weights → Rat
  | [] => 0
  | (d,c)::rest => c*(1-residue d k) + errorAt k rest

end CleanPeaches.Turn
