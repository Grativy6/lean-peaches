/- Count the first marked bit, starting at one. A synthetic test word
   keeps the opening pattern of the workshop receipt. This exercise
   checks a string only, with all leading zeroes preserved.
-/
namespace RefundSlip

def sample : String := "0000b00000000000000000000000000000000000"

-- Only lowercase hexadecimal is accepted. No fallback for bad digits.
def digit (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else none

def bits : List Char → Option (List Bool)
  | [] => some []
  | c :: cs => do
    let d ← digit c
    let rest ← bits cs
    return d.testBit 3 :: d.testBit 2 :: d.testBit 1 :: d.testBit 0 :: rest

def firstOne : List Bool → Option Nat
  | [] => none
  | true :: _ => some 1
  | false :: bs => (firstOne bs).map Nat.succ

def refundBits := bits sample.toList

set_option maxRecDepth 4096 in
theorem all_forty_digits : sample.length = 40 ∧
    refundBits.map List.length = some 160 := ⟨rfl, rfl⟩

set_option maxRecDepth 4096 in
theorem sixteen_zeroes_then_one :
    refundBits.map (fun bs => bs.take 17) =
      some (List.replicate 16 false ++ [true]) := rfl

set_option maxRecDepth 4096 in
theorem first_one_is_seventeenth :
    refundBits.bind firstOne = some 17 := rfl

-- Controls. The last bit of the fourth digit is position 16.
-- A malformed suffix must invalidate even a perfectly readable prefix.
example : (bits "0001b".toList).bind firstOne = some 16 := rfl
example : (bits "00004".toList).bind firstOne = some 18 := rfl
example : (bits "00000".toList).bind firstOne = none := rfl
example : bits "0000bg".toList = none := rfl

end RefundSlip
