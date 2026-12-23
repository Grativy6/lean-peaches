import ExampleTree
import StripeCongruence
import FourMissing

namespace Stripes.Frequency
open Stripes.Tree

/-- The extra precision needed to keep both the degree and the
    reserved address of an old linear factor. -/
def precision (v code d H : ℕ) :=
  max (v+1) (v+if code=0 then 0 else H-d)

def stable (a d c v code H x : ℕ) : Bool :=
  let q := precision v code d H - totalCost a d c
  decide (50 ≤ H ∧ H ≤ 55 ∧ (code=0 ∨ x ≤ c ∨ 2^50 ≤ x)) &&
  (secure 52 a d q c ||
    (decide (code=0) && secure 53 a d q c && checkJet (K+2^52) a d c v code))

/-- One earlier certificate ended after 50 digits, between K and 2^50.
    Replace just that leaf by a more precise one with the same tally. -/
def widen (a d : ℕ) : Cover → Bool
  | .leaf c v code H x =>
      stable a d c v code H x ||
        decide (a=45 ∧ d=6 ∧ extra code=1 ∧ early a c=1)
  | .fork l r => widen a (d+1) l && widen (a+2^d) (d+1) r

set_option maxRecDepth 50000
set_option maxHeartbeats 25000000

theorem replacement :
    accept K 45 6 98 98 1 51 2216615441596461 ∧
    stable 45 6 98 98 1 51 2216615441596461 := by decide +kernel

theorem whole : widen 0 0 Example.part0d0 := by decide +kernel

end Stripes.Frequency
