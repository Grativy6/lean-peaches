import ThirdChoice

namespace SixQuestions
open Overlap Printer RunNames ThirdChoice
abbrev Cell := Nat × Nat
abbrev Block := List Cell
abbrev Pattern := List Block
def axis := [0,1,2,3,4,5,6,7]
def board : Block :=
  [(1,6),(3,4),(2,5),(5,2),(4,3),(6,1),
   (1,2),(1,4),(2,1),(2,4),(4,1),(4,2),
   (0,7),(7,0),(0,3),(0,5),(0,6),(3,0),(5,0),(6,0),
   (0,1),(0,2),(0,4),(1,0),(2,0),(4,0),(0,0)]

-- Include the pivot. Each side of its rectangle can vary only on live cells.
def picks : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => let r := picks xs; r ++ r.map (x :: ·)
def options (p : Nat) (available : Nat → Bool) :=
  (picks (axis.filter (fun x => x != p && available x))).map (p :: ·)
def tile (x y : List Nat) : Block := x.flatMap (fun i => y.map (fun j => (i,j)))
def here (s : Block) (p : Cell) : Pattern :=
  let rows := options p.1 (fun i => s.contains (i,p.2))
  let cols := options p.2 (fun j => s.contains (p.1,j))
  (rows.flatMap (fun x => cols.map (tile x))).filter
    (fun t => decide (3 ≤ t.length) && t.all (fun z => s.contains z))
def remove (s t : Block) := s.filter (fun z => !(t.contains z))

-- At fuel zero keep even an unfinished prefix. This weakens the test safely.
def patterns : Nat → Block → List Pattern
  | 0, _ => [[]]
  | _+1, [] => [[]]
  | d+1, p::s => (here (p::s) p).flatMap (fun t =>
      (patterns d (remove (p::s) t)).map (t :: ·))

def comp (i : Nat) : Cell := (i,7-i)
def coord (a : Bool) (z : Cell) := if a then z.1 else z.2
def say (a : Bool) (m : List Nat) (z : Cell) := m.contains (coord a z)
def same (q : Cell → Bool) : Block → Bool
  | [] => true
  | p::s => s.all (fun x => q x == q p)
def belongs (q : Cell → Bool) (v : Bool) : Block → Bool
  | [] => false
  | p::_ => q p == v
def part (q : Cell → Bool) (v : Bool) (x : List Nat) :=
  x.filter (fun i => q (comp i) == v)

-- A valid bit agrees on every projection of each block. Replacing an index by
-- a block's representative preserves the answer, even on a partial cover.
def merge (a : Bool) (i : Nat) : Block → Nat
  | [] => i
  | p::s => if (p::s).any (fun z => coord a z == i) then coord a p else i
def rep (a : Bool) (groups : Pattern) (i : Nat) := groups.foldl (merge a) i
def menus (a : Bool) (groups : Pattern) :=
  let f := rep a groups
  (picks (axis.map f).eraseDups).map (fun m => axis.filter (fun i => m.contains (f i)))

-- If a question tears a group in two it cannot begin a tree with that pattern.
def blocked : Nat → Pattern → List Nat → Bool
  | 0, _, x => decide (4 < x.length)
  | d+1, groups, x =>
    decide (4 < x.length) && [true,false].all (fun a =>
      (menus a groups).all (fun m =>
        let q := say a m
        !(groups.all (same q)) ||
        [true,false].any (fun v =>
          blocked d (groups.filter (belongs q v)) (part q v x))))

end SixQuestions
