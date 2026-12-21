import Std

/-!
All constant coordinates use denominator 12 and coefficients of
1, sqrt 5 and sqrt 2. The last two integer labels track two
horizontal vectors. Their actual realization is in Sideways.lean.
-/
namespace Twelve

abbrev C := Int × Int × Int
abbrev V := C × C × C
abbrev Q := Int × Int × Int × Int
abbrev Mark := V × Int × Int

def z : C := (0,0,0)
def e : C := (12,0,0)
def f : C := (6,6,0)
def p : C := (-6,6,0)
def neg (a : C) : C := (-a.1,-a.2.1,-a.2.2)
def plus (a b : C) : C := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def diag (a : C) : V := (a,a,a)
def add (a b : V) : V :=
  (plus a.1 b.1,plus a.2.1 b.2.1,plus a.2.2 b.2.2)
def rev (a : V) : V := (neg a.1, neg a.2.1, neg a.2.2)
def sum (a b : Mark) : Mark :=
  (add a.1 b.1, a.2.1+b.2.1, a.2.2+b.2.2)
def just (v : V) : Mark := (v,0,0)

def u : C := (3,-3,3)
def v : C := (6,2,-2)
def w : C := (3,1,-1)
def first : List V := [(z,f,neg e),(z,f,e),(neg e,z,f),(e,z,f),(neg f,e,z),(f,e,z)]
def extra : List Mark := [(diag u,1,0),(diag (neg u),1,0),
  (diag v,0,1),(diag (neg v),0,1),(diag w,-1,-1),(diag (neg w),-1,-1)]
def arrows := first.map just ++ extra
def center : V := (z,plus e f,f)
def selected (m : Nat) : Mark := arrows.zipIdx.foldl
  (fun a (x,i) => if m.testBit i then sum a x else a) (just (diag z))
def corner (m : Nat) := sum (selected m) (just (rev center))

def square (a : C) : Q :=
  let x := a.1
  let y := a.2.1
  let t := a.2.2
  (x*x+5*y*y+2*t*t, 2*x*y, 2*x*t, 2*y*t)
def addQ (m n : Q) : Q :=
  (m.1+n.1,m.2.1+n.2.1,m.2.2.1+n.2.2.1,m.2.2.2+n.2.2.2)
def mag (x : V) := addQ (square x.1) (addQ (square x.2.1) (square x.2.2))
def d2 (x y : V) := mag (add x (rev y))
def cyclic (x y r : C) : List V := [(x,y,r),(y,r,x),(r,x,y)]
def rect (x y : C) : List V :=
  [x,neg x].flatMap fun a => [y,neg y].flatMap fun b => cyclic z a b
def box (x : C) : List V := [x,neg x].flatMap fun a => [x,neg x].flatMap fun b =>
  [x,neg x].map fun c => (a,b,c)
def octFace := (cyclic z p f).map (add (diag (0,-4,4)))
def tetFace := (cyclic (neg e) p z).map (add (diag (6,-2,2)))

def tet := [2375,2405,2381,1424]
def oct := [1615,1639,1645,2480,2456,2450]
def cube := [58,57,10,9,54,53,6,5]
def ico := [1351,1381,1357,2747,2730,2750,1348,1365,1345,2744,2714,2738]
def dod := [47,35,44,32,31,19,28,16,62,59,42,49,8,22,14,55,41,1,4,21]
def all := tet ++ oct ++ cube ++ ico ++ dod

def check (ids : List Nat) (ps : List V) (n degree : Nat) (radius : Q)
    (rest : List (Q × Nat)) : Bool :=
  ids.all (fun m => 0 < m && m < 4096) &&
  ids.map corner == ps.map just &&
  ps.length == n && ps.eraseDups.length == n && ps.foldl add (diag z) == diag z &&
  1 + degree + rest.unzip.2.sum == n &&
  ps.all fun x =>
    let ds := ps.map (d2 x)
    mag x == radius && ds.count (0,0,0,0) == 1 &&
    ds.count (576,0,0,0) == degree && rest.all fun t => ds.count t.1 == t.2

set_option maxHeartbeats 6000000
theorem first_six : first.all (fun x => mag x == (360,72,0,0)) = true ∧
    arrows.length = 12 ∧ selected 63 = just (add center center) ∧
    selected 4032 = just (diag z) := by decide +kernel

theorem four_shifts : selected 1344 = just (diag e) ∧
    selected 1600 = just (diag (0,-4,4)) ∧ selected 2368 = just (diag (6,-2,2)) ∧
    selected 1408 = just (diag (6,6,-6)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem tetrahedron : check tet (tetFace ++ [diag (0,0,-6)]) 4 3 (216,0,0,0) []
    = true := by decide +kernel
theorem octahedron : check oct (octFace ++ octFace.map rev) 6 4 (288,0,0,0)
    [((1152,0,0,0),1)] = true := by decide +kernel
theorem hexahedron : check cube (box e) 8 3 (432,0,0,0)
    [((1152,0,0,0),3),((1728,0,0,0),1)] = true := by decide +kernel
theorem icosahedron : check ico (rect f e) 12 5 (360,72,0,0)
    [((864,288,0,0),5),((1440,288,0,0),1)] = true := by decide +kernel
theorem dodecahedron : check dod (box f ++ rect e (plus f e)) 20 3 (648,216,0,0)
    [((864,288,0,0),6),((1728,576,0,0),6),((2016,864,0,0),3),((2592,864,0,0),1)]
      = true := by decide +kernel
theorem fifty : (all.map corner).eraseDups.length = 50 ∧
    all.all (fun m => (corner m).2 == (0,0)) = true := by decide +kernel
end Twelve
