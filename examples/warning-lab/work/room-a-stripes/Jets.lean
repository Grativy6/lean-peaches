import ExactSplit

namespace Stripes.Tree

/-- Coefficients below the cutoff only. Multiplication by x + y X. -/
def linear (x y : ℤ) (l : List ℤ) : List ℤ :=
  List.zipWith (fun u v => x*u+y*v) l (0::l)

def plusScaled (l : List ℤ) (z : ℤ) (b : List ℤ) : List ℤ :=
  List.zipWith (fun u v => u+z*v) l b

def jet (k a d width : ℕ) : ℕ → List ℤ × List ℤ × ℕ
  | 0 =>
    let one := 1 :: List.replicate width 0
    (one,linear a (2^d) one,1)
  | i+1 =>
    let (l,b,c) := jet k a d width i
    let n := c*(k-i)/(i+1)
    let x := (a:ℤ)-(i+1)
    let w := (-2:ℤ)^(i+1)*n
    (plusScaled (linear x (2^d) l) w b,linear x (2^d) b,n)

/-- 0 encodes a unit, 1 and 2 encode X and 1+X. -/
def matchesCode (l : List ℤ) (width v code : ℕ) : Bool :=
  (List.range (width+1)).all (fun i =>
    (l[i]?.getD 0) % (2:ℤ)^(v+1) ==
    (if i=0 ∧ code≠1 ∨ i=1 ∧ code≠0 then (2:ℤ)^v else 0))

def checkJet (k a d c v code : ℕ) : Bool :=
  let width := v/d
  let l := (jet k a d width c).1
  matchesCode l width v code

end Stripes.Tree
