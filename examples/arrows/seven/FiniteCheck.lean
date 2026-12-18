import Std

/- Exact finite checks for Seven Chairs. The reductions from real geometry
are in README.md. V stores coefficients in the order 1,1,1,φ,φ,φ for
three coordinates. Pairs represent a+bφ, with φ²=1+φ. -/
namespace Six
structure V where
  x : Int
  y : Int
  z : Int
  u : Int
  v : Int
  w : Int
  deriving BEq, Repr

def zero : V := ⟨0,0,0,0,0,0⟩
def V.plus (a b : V) : V :=
  ⟨a.x+b.x,a.y+b.y,a.z+b.z,a.u+b.u,a.v+b.v,a.w+b.w⟩
def V.neg (a : V) : V := ⟨-a.x,-a.y,-a.z,-a.u,-a.v,-a.w⟩
def V.twice (a : V) := a.plus a
def V.list (a : V) := [a.x,a.y,a.z,a.u,a.v,a.w]
def V.pos (a : V) : Bool :=
  if a.x != 0 then a.x > 0 else if a.y != 0 then a.y > 0 else
  if a.z != 0 then a.z > 0 else if a.u != 0 then a.u > 0 else
  if a.v != 0 then a.v > 0 else a.w > 0

def linear (a b : V) : Int :=
  a.x*b.x + a.y*b.y + a.z*b.z + a.u*b.u + a.v*b.v + a.w*b.w

def dot (a b : V) : Int × Int :=
  let t := a.u*b.u + a.v*b.v + a.w*b.w
  (a.x*b.x + a.y*b.y + a.z*b.z + t,
   a.x*b.u + a.y*b.v + a.z*b.w + a.u*b.x + a.v*b.y + a.w*b.z + t)

def forms : List V :=
  [⟨1,0,0,0,0,-1⟩,⟨1,0,0,0,0,1⟩,⟨1,0,0,1,-1,0⟩,⟨1,0,0,1,1,0⟩,
   ⟨0,1,0,-1,0,0⟩,⟨0,1,0,0,1,-1⟩,⟨0,1,0,0,1,1⟩,⟨0,1,0,1,0,0⟩,
   ⟨0,0,1,-1,0,1⟩,⟨0,0,1,0,-1,0⟩,⟨0,0,1,0,1,0⟩,⟨0,0,1,1,0,1⟩]

def domain : List V :=
  let s : List Int := [-1,0,1]
  ([(1,0,0),(0,1,0),(0,0,1)] : List (Int × Int × Int)).flatMap fun (a,b,c) =>
    s.flatMap fun d => s.flatMap fun e => s.map fun f => ⟨a,b,c,d,e,f⟩

def testD (a : V) : Bool :=
  let unit := fun x y : Int => x*x+y*y == 1
  unit (a.u-a.x) a.v && unit (a.v-a.y) a.w && unit (a.w-a.z) a.u

theorem options : (domain.filter testD == forms) = true := by decide +kernel

def combinations : Nat → List V → List (List V)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, a::rest => (combinations k rest).map (a :: ·) ++ combinations (k+1) rest

def matrix (f cols : List V) := f.map fun a => cols.map (linear a)
def gram (cols : List V) := cols.map fun a => cols.map (dot a)

def fourI : List (List Int) := [[4,0,0,0,0,0],[0,4,0,0,0,0],[0,0,4,0,0,0],
  [0,0,0,4,0,0],[0,0,0,0,4,0],[0,0,0,0,0,4]]

inductive Witness where
  | singular (kernel : V)
  | basis (cols : List V) (reordered : List V) (canonical : List V)

def absolute (v : V) := if v.pos then v else v.neg

def equivalent (cols reord canonical : List V) : Bool :=
  reord.length == 6 && canonical.length == 6 &&
  (reord.map absolute).eraseDups.length == 6 &&
  (reord.map absolute).all (canonical.map absolute).contains && gram cols == gram reord

def validate (classes : List (List V)) (f : List V) : Witness → Bool
  | .singular k => k != zero && f.all (fun x => linear x k == 0)
  | .basis cols reord canonical =>
    matrix f cols == fourI && classes.contains canonical && equivalent cols reord canonical

/-- One block per common support. Each axis chooses a sign independently
for every included column. -/
def boxes : List V → List (List V)
  | [] => [[zero]]
  | c::cs =>
    (boxes cs).flatMap fun b => [b, b.map (c.plus ·) ++ b.map (c.neg.plus ·)]

/-- Degree at most one rules out three mutually adjacent rays.
Only one of each opposite pair is kept. -/
def addRay (k : Int × Int) (v : V) : List ((Int × Int) × List V) → List ((Int × Int) × List V)
  | [] => [(k,[v])]
  | (r,g)::gs => if k == r then (r,v::g)::gs else (r,g)::addRay k v gs

def gather (rays : List V) : List ((Int × Int) × List V) :=
  rays.foldl (fun acc v => if v.pos then addRay (dot v v) v acc else acc) []

def okBlock (rays : List V) : Bool :=
  (gather rays).all (fun (_,g) =>
    g.all fun a => (g.filter (fun b => dot a b == (0,0))).length ≤ 1)

def okBasis (cols : List V) : Bool := cols.length == 6 && (boxes cols).all okBlock

def original : List V :=
  [⟨0,1,0,0,0,1⟩,⟨0,1,0,0,0,-1⟩,⟨0,0,1,1,0,0⟩,
   ⟨0,0,1,-1,0,0⟩,⟨1,0,0,0,1,0⟩,⟨1,0,0,0,-1,0⟩]

/-- Check configurations of even/odd difference parities, using a
permutation and a sign choice on the six original directions. -/
def parityBox (odd : Nat) (cols : List V) :=
  let shifted := (cols.take odd).foldl (fun b c =>
    b.map (c.plus ·) ++ b.map (c.neg.plus ·)) [zero]
  (cols.drop odd).foldl (fun b c =>
    b ++ b.map (c.twice.plus ·) ++ b.map (c.twice.neg.plus ·)) shifted

def parity (mask : Nat) : List V :=
  let odd := (List.range 6).filter (fun i => mask.testBit i)
  let even := (List.range 6).filter (fun i => !(mask.testBit i))
  parityBox odd.length ((odd ++ even).map (fun i => original[i]?.getD zero))

def cases := combinations 6 forms

def batch (offset : Nat) (classes : List (List V)) (ws : List Witness) : Bool :=
  let part := (cases.drop offset).take ws.length
  part.length == ws.length && (part.zip ws).all (fun (f,w) => validate classes f w)

theorem total : cases.length = 924 := by decide +kernel

end Six
