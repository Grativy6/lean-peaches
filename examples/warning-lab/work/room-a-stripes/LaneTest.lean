import BundleCheck

/- Fixed-width coefficient slots. Products are formed before the
   low bits of each slot are selected. -/
namespace Stripes.Lanes

/-- The low v bits in each of n slots of size q. -/
def bits (q v n : ℕ) := (2^v-1)*((2^(q*n)-1)/(2^q-1))

def change (a j M : ℕ) := (a+M-j)%M
def weight (j b M : ℕ) :=
  let t := (2^j*b)%M
  if j%2=0 then t else (M-t)%M

def walk (k a y M B mask : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, (a%M + B*y) &&& mask, 1)
  | i+1 =>
    let (p,b,z) := walk k a y M B mask i
    let next := z*(k-i)/(i+1)
    let f := change a (i+1) M+B*y
    let w := weight (i+1) next M
    ((f*p+w*b) &&& mask, (f*b) &&& mask, next)

/-- The two packed polynomials use the same binomial recurrence.
    A mask is applied at each step, including subtraction via
    nonnegative residues. -/
def fast (k a d c v code : ℕ) :=
  let M := 2^(v+1)
  let q := 2*(v+1)+2
  let B := 2^q
  let packed := walk k a (2^d) M B (bits q (v+1) (v/d+1)) c
  let want := (if code=1 then 0 else 1)+(if code=0 then 0 else B)
  packed.1 == 2^v*want

def check (k a d c v code H x : ℕ) : Bool :=
  decide (0 < d ∧ d ≤ v ∧ d ≤ H ∧ k < 2^H ∧ c ≤ k ∧ a < 2^d ∧ c < a+2^d) &&
  decide ((2:ℤ)^(v+H+(if code=0 then 0 else H-d)) ∣
    2^c*(Bundle.read k (a+2^d) c).2.1) &&
  fast k a d c v code &&
  (code==0 || (decide (x<2^H ∧ x%2^d=a ∧ (x≤c ∨ k<x)) &&
     decide ((2:ℤ)^(v+(H-d)) ∣ (Bundle.read k x c).1)))

def valid (k a d : ℕ) : Tree.Cover → Bool
  | .leaf c v code H x => check k a d c v code H x
  | .fork p q => valid k a (d+1) p && valid k (a+2^d) (d+1) q

def total (k cost : ℕ) (tree : Tree.Cover) :=
  let tag := Tree.tally 0 0 tree
  valid k 0 0 tree && decide (tag.2=tag.1+1+cost)

def verify (k : ℕ) : List Tree.Cover → Bool
  | [] => true
  | t :: rest => total k 0 t && verify (k+1) rest

def principal : ℕ := 9985152333594297462852007050927693361216
def atBit (j : ℕ) := principal+j*2^136
def twin : ℕ := principal%2^83-17

end Stripes.Lanes
