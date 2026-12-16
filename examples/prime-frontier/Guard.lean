import Size
import PrimeTable

/-! A certificate consists of the primes in order and the lengths of
the chosen prefixes, ending implicitly with the entire list. -/
namespace PrimeWorkshop.Frontier.Mask

def checkSteps (n : ℕ) (ys : List ℕ) (data : ℕ) : List ℕ → Bool
  | [] => priced ys.length data ys.length
  | b::bs => priced ys.length data b && checkSteps n ys (step n ys data) bs

def check (n : ℕ) (ps bs : List ℕ) :=
  dominates n ps && checkSteps n (ps.map (marked n)) 1 bs

abbrev Hint := List ℕ × List ℕ

def rows (n : ℕ) : List Hint → Bool
  | [] => true
  | (ps,bs)::tail => check n ps bs && rows (n+1) tail

end PrimeWorkshop.Frontier.Mask
