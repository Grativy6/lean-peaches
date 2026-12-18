import Std

/- Equal edges, common center, thirteen equal arrows. A coordinate is
a + b sqrt(5) + c sqrt(2). Arrow numerators have denominator 2.
Centered vertices have denominator 4. The extra coefficient in a
squared length multiplies sqrt(10). -/
namespace CommonEdge

structure Coord where
  a : Int
  b : Int
  c : Int
  deriving BEq, DecidableEq
abbrev V := Coord × Coord × Coord
abbrev Q := Int × Int × Int × Int

def z : Coord := ⟨0,0,0⟩
def a (n : Int) : Coord := ⟨n,0,0⟩
def b (n : Int) : Coord := ⟨0,n,0⟩
def c (n : Int) : Coord := ⟨0,0,n⟩
def Coord.plus (p q : Coord) : Coord := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩
def Coord.neg (p : Coord) : Coord := ⟨-p.a,-p.b,-p.c⟩
def plus (p q : V) : V := (p.1.plus q.1,p.2.1.plus q.2.1,p.2.2.plus q.2.2)
def neg (p : V) : V := (p.1.neg,p.2.1.neg,p.2.2.neg)

def arrows : List V := [
  (z,b (-1),a (-1)), (z,b (-1),a 1), (b (-1),z,a (-1)), (z,a 1,b 1),
  (a (-1),a 2,a (-1)), (a 1,z,b (-1)), (b (-1),a 1,z),
  (a 1,a 1,a (-2)), (a 1,a 1,a 2), (a 1,a 2,a (-1)), (a 1,a 2,a 1),
  (⟨-1,0,1⟩,⟨1,0,1⟩,z), (⟨1,0,1⟩,⟨-1,0,1⟩,z)]

def zero : V := (z,z,z)
def center : V := (⟨4,-2,2⟩,⟨10,-2,2⟩,a (-2))
def selected (mask : Nat) : V := arrows.zipIdx.foldl
  (fun p (q,i) => if mask.testBit i then plus p q else p) zero
def point (m : Nat) := plus (plus (selected m) (selected m)) (neg center)
def sq (x : Coord) : Q :=
  (x.a*x.a + 5*x.b*x.b + 2*x.c*x.c, 2*x.a*x.b, 2*x.a*x.c, 2*x.b*x.c)
def add4 (p q : Q) : Q :=
  (p.1+q.1,p.2.1+q.2.1,p.2.2.1+q.2.2.1,p.2.2.2+q.2.2.2)
def mag (v : V) := add4 (sq v.1) (add4 (sq v.2.1) (sq v.2.2))
def d2 (x y : V) := mag (plus x (neg y))

theorem common : arrows.length = 13 ∧
    arrows.all (fun x => mag x == (6,0,0,0)) = true ∧ selected 8191 = center := by
  decide +kernel

def cyclic (x y : Coord) : List V :=
  [x,x.neg].flatMap fun j => [y,y.neg].flatMap fun k =>
    [(z,j,k),(j,k,z),(k,z,j)]
def boxCorners (x : Coord) : List V :=
  [x,x.neg].flatMap fun j => [x,x.neg].flatMap fun k =>
    [x,x.neg].map fun l => (j,k,l)
def tetraFrame : List V :=
  [(⟨2,0,2⟩,⟨-2,0,2⟩,z),(⟨2,0,-2⟩,⟨-2,0,-2⟩,z),
    (a (-2),a 2,a 4),(a (-2),a 2,a (-4))]
def octaFrame : List V :=
  [(a 4,a (-4),z),(a (-4),a 4,z),(c 2,c 2,a 4),(c 2,c 2,a (-4)),
    (c (-2),c (-2),a 4),(c (-2),c (-2),a (-4))]

def tetra := [2493,3650,902,7046]
def cube := [2241,2369,2770,2898,4997,5510,6037,5626]
def octa := [2897,445,1602,6589,7746,4998]
def ico := [2627,2512,2758,2886,2469,4682,2998,3018,5009,5522,5059,5564]
def dode := [2262,2390,4179,3664,2663,4447,2548,2892,4337,5194,2997,3530,
  5299,5643,3744,5528,4527,6096,5801,6018]

def check (ids : List Nat) (target : List V) (n degree : Nat) (radius : Q)
    (rest : List (Q × Nat)) : Bool :=
  let ps := ids.map point
  ps.length == n && target.length == n && target.eraseDups.length == n &&
  target.all ps.contains && ps.all target.contains &&
  ids.all (fun i => 0 < i && i < 8192) &&
  ps.foldl plus zero == zero &&
  1 + degree + rest.unzip.2.sum == n &&
  target.all fun p =>
    let ds := target.map (d2 p)
    mag p == radius && ds.count (0,0,0,0) == 1 &&
    ds.count (64,0,0,0) == degree && rest.all fun q => ds.count q.1 == q.2

set_option maxHeartbeats 4000000

theorem tetrahedron : check tetra tetraFrame 4 3 (24,0,0,0) [] = true := by decide +kernel

theorem hexahedron : check cube (boxCorners (a 4)) 8 3 (48,0,0,0)
    [((128,0,0,0),3),((192,0,0,0),1)] = true := by decide +kernel

theorem octahedron : check octa octaFrame 6 4 (32,0,0,0)
    [((128,0,0,0),1)] = true := by decide +kernel

theorem icosahedron : check ico (cyclic (a 4) ⟨2,2,0⟩) 12 5 (40,8,0,0)
    [((96,32,0,0),5),((160,32,0,0),1)] = true := by decide +kernel

theorem dodecahedron : check dode
    (boxCorners ⟨2,2,0⟩ ++ cyclic (a 4) ⟨6,2,0⟩) 20 3 (72,24,0,0)
    [((96,32,0,0),6),((192,64,0,0),6),((224,96,0,0),3),((288,96,0,0),1)]
      = true := by decide +kernel

theorem fifty : ((tetra ++ cube ++ octa ++ ico ++ dode).map point).eraseDups.length = 50 := by
  decide +kernel

end CommonEdge
