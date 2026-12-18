import RoomFor54
namespace MoreRoom
open RoomFor54

/-- One condition for all repeated hits modulo a trial divisor. -/
def filterRow (w q r : Nat) : Nat :=
  let b := stripe (10*q) ((3*w+q)/q+1)
  let f := b >>> (10*r) ||| b >>> (10*(r+w)) ||| b >>> (10*(r+w+w))
  let z := stripe 10 w
  z &&& (z ^^^ f)

def choices (w q : Nat) : List Nat :=
  ((List.range q).map (filterRow w q)).filter (fun x => x % 2 == 1)

def cut : List (List Nat) → Nat → Bool
  | [], x => Nat.ble (Nat.mod x 1023) 41
  | row :: rest, x =>
      Nat.ble (Nat.mod x 1023) 41 || row.all (fun t => cut rest (Nat.land x t))


def tailPrimes : List Nat := [11,13,17,19,23,29,31,37,41]

def firstMask (w a : Nat) :=
  stripe 10 w &&& filterRow w 2 (a%2) &&& filterRow w 3 (a%3) &&&
    filterRow w 5 (a%5) &&& filterRow w 7 (a%7)

def tested (w a : Nat) : Bool :=
  let x := firstMask w a
  if x % 2 == 1 then cut (tailPrimes.map (choices w)) x else true

def checkSlice (w start len : Nat) := (List.range' start len).all (tested w)


theorem slice_join {w start n m : Nat}
    (a : checkSlice w start n = true) (b : checkSlice w (start+n) m = true) :
    checkSlice w start (n+m) = true := by
  unfold checkSlice at *
  rw [← List.range'_append_1, List.all_append, a, b]
  rfl

end MoreRoom
