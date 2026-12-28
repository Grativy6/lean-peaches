import Through64
namespace Screens
open Window.Rung Window.Samples Window.Shorter
def one (k n : Nat) :=
  decide (n≤k) || n == 2*k+1 || (!gate k 37 n && !(gate k 13 n && gate k 19 n))
def both (k : Nat) (s : Seed) := (List.range 15).all fun j => one k (lift k s j).r
def sheet (k : Nat) := (seeds k 32).all (both k)
end Screens
