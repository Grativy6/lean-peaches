import Std

/- A quarter turn. All points and arrow lengths are doubled here.
   (a,b,c) represents a + b*phi + c*r, r^2 = 10 - 4*phi.
   Bit zero selects the first arrow. -/
namespace QuarterTurn
abbrev C := Int × Int × Int
abbrev V := C × C × C
abbrev Q := Int × Int × Int × Int

def z : C := (0,0,0)
def e : C := (2,0,0)
def p : C := (-2,2,0)
def f : C := (0,2,0)
def r : C := (0,0,1)
def u : C := (1,0,0)
def plus (a b : C) : C := (a.1+b.1, a.2.1+b.2.1, a.2.2+b.2.2)
def neg (a : C) : C := (-a.1, -a.2.1, -a.2.2)
def add (a b : V) : V := (plus a.1 b.1, plus a.2.1 b.2.1, plus a.2.2 b.2.2)
def rev (a : V) : V := (neg a.1, neg a.2.1, neg a.2.2)
def sq (x : C) : Q :=
  let a := x.1
  let b := x.2.1
  let c := x.2.2
  (a*a+b*b+10*c*c, 2*a*b+b*b-4*c*c, 2*a*c, 2*b*c)
def addQ (m n : Q) : Q :=
  (m.1+n.1,m.2.1+n.2.1,m.2.2.1+n.2.2.1,m.2.2.2+n.2.2.2)
def mag (v : V) : Q := addQ (sq v.1) (addQ (sq v.2.1) (sq v.2.2))
def arrows : List V := [
  (z,e,neg p),(z,e,p),(neg p,z,e),(p,z,e),(neg e,p,z),(e,p,z),
  (z,neg p,neg e),(r,u,neg u),(r,neg u,u),(neg r,u,u)]
def center : V := (z,f,e)
def selected (m : Nat) : V := arrows.zipIdx.foldl (fun a (x,i) =>
  if m.testBit i then add a x else a) (z,z,z)
def point (m : Nat) := add (selected m) (rev center)
def box (a : C) : List V := [a,neg a].flatMap fun x => [a,neg a].flatMap fun y =>
  [a,neg a].map fun w => (x,y,w)
def rect (a b : C) : List V := [a,neg a].flatMap fun x => [b,neg b].flatMap fun y =>
  [(z,x,y),(x,y,z),(y,z,x)]
def hit (m : List Nat) (v : List V) : Bool :=
  m.all (fun i => 0 < i && i < 1024) && m.map point == v
def cubeIds := [58,57,10,9,54,53,6,5]
def dodeIds := [47,35,44,32,31,19,28,16,62,59,42,49,8,22,14,55,41,1,4,21]
def icoIds := [700,891,802,688,888,786,652,887,801,640,884,785]
def midIds := [818,817,696,648,890,886,769,770,644,692,885,889]
def line (i : Fin 6) : V :=
  match i.val with
  | 0 => (z,p,p)
  | 1 => (z,p,neg p)
  | 2 => (p,p,z)
  | 3 => (p,neg p,z)
  | 4 => (p,z,p)
  | _ => (neg p,z,p)
def lines := List.ofFn line
def right (i j : Fin 6) : Bool := mag (add (line i) (line j)) == (32,-16,0,0)

set_option maxHeartbeats 3000000

theorem equal_lengths : arrows.length = 10 ∧
    arrows.all (fun a => mag a == (12,-4,0,0)) = true ∧ point 63 = center := by
  decide +kernel

theorem cube : hit cubeIds (box p) = true := by decide +kernel
theorem dodecahedron : hit dodeIds (box e ++ rect p f) = true := by decide +kernel
theorem icosahedron : hit icoIds (rect p e) = true := by decide +kernel
theorem middle : hit midIds (lines ++ lines.map rev) = true := by decide +kernel

theorem common_radius : ∀ i, mag (line i) = (16,-8,0,0) := by decide +kernel

theorem partners : ∀ i j, right i j = true ↔
    (i.val / 2 = j.val / 2 ∧ i ≠ j) := by decide +kernel

theorem no_triple : ∀ i j k, right i j = true → right i k = true → right j k = false := by
  decide +kernel

/-- Check every mask, even zero, for both smaller circumradii. -/
def valid (m : Nat) : Bool :=
  let n := mag (point m)
  n != (12,-6,0,0) && (n != (16,-8,0,0) || midIds.contains m)

set_option maxHeartbeats 20000000 in
theorem no_other_hits : (List.range 1024).all valid = true := by decide +kernel

end QuarterTurn
