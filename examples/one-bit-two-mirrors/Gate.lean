import Base

/-!
A finite certificate for an unbounded path invariant.

T is a bitset of positions already charged against the edit budget.
A witness is a pair of still untouched positions a,b with the proposed
color j which would make a monochromatic sum at i. Repeated positions
are allowed. A certificate can either exhibit k disjoint witnesses,
or recurse after charging one endpoint of a single witness.

The numeric data are untrusted hints. Invalid hints cannot prove a claim.
-/
namespace Mirrors.Gate

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def ins (t i : Nat) := t ||| (1 <<< i)

def held (t j a : Nat) : Bool :=
   locked.testBit a && !t.testBit a && (entry a == j) && (0 < a) && (a ≤ 545)

def edge (t i j a b : Nat) : Bool :=
  held t j a && held t j b &&
  (a + b == i || i + a == b || (a == b && i+i == a))

def lo (n : Nat) := n &&& 1023
def hi (n : Nat) := lo (n >>> 10)

def pack (i j : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, t, z =>
    let a := lo z
    let b := hi z
    edge t i j a b && pack i j k (ins (ins t a) b) (z >>> 20)

def sub (z j : Nat) := z >>> ((z >>> (10 + 16*j)) &&& 65535)

def check : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, t, z =>
    let i := lo z
    t.testBit i && ((List.range 6).all fun j =>
      let p := sub z j
      let a := lo (p >>> 1)
      let b := hi (p >>> 1)
      (entry i == j) ||
        (if p.testBit 0 then
          edge t i j a b &&
          check k (ins t a) (p >>> 37) &&
          (a == b || check k (ins t b) (p >>> (37 + ((p >>> 21) &&& 65535))))
        else pack i j (k+1) t (p >>> 1)))

def root (i z : Nat) : Bool :=
  !locked.testBit i || check 5 (ins 0 i) z

end Mirrors.Gate
