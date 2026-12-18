import Std

/- All coordinates have denominator 3. Entries of C represent numerators
a + bφ + c√2 + dφ√2. See the real-valued derivation in Split.lean. -/
namespace Seven
structure C where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving BEq, DecidableEq
def O : C := ⟨0,0,0,0⟩
def X : C := ⟨3,0,0,0⟩
def T : C := ⟨0,3,0,0⟩
def K : C := ⟨1,-1,0,1⟩
def L : C := ⟨0,-1,1,-1⟩
def C.add (p q : C) : C := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def C.neg (p : C) : C := ⟨-p.a,-p.b,-p.c,-p.d⟩
def C.sub (p q : C) := p.add q.neg

def mul (p q : C) : C :=
  let ⟨a,b,c,d⟩ := p
  let ⟨e,f,g,h⟩ := q
  ⟨a*e+b*f+2*(c*g+d*h), a*f+b*e+b*f+2*(c*h+d*g+d*h),
   a*g+b*h+c*e+d*f, a*h+b*g+b*h+c*f+d*e+d*f⟩

structure Vec where
  x : C
  y : C
  z : C
  deriving BEq, DecidableEq
def add (p q : Vec) : Vec := ⟨p.x.add q.x,p.y.add q.y,p.z.add q.z⟩
def neg (p : Vec) : Vec := ⟨p.x.neg,p.y.neg,p.z.neg⟩
def dot (p q : Vec) : C := ((mul p.x q.x).add (mul p.y q.y)).add (mul p.z q.z)
def A : Vec := ⟨O,K,(T.sub X).add L⟩
def G : Vec := ⟨O,X.sub K,X.sub L⟩
def arrows : List Vec :=
  [A,⟨O,X,T.neg⟩,⟨T,O,X⟩,⟨T.neg,O,X⟩,⟨X,T,O⟩,⟨X,T.neg,O⟩,G]
def center : Vec := ⟨X,X,X⟩
def point (s : Nat) := (arrows.zipIdx).foldl
  (fun p (q,i) => if s.testBit i then add p q else p) (neg center)

theorem split_arrow : add A G = ⟨O,X,T⟩ := by decide +kernel
theorem same_center : point 127 = center ∧ point 0 = neg center := by decide +kernel
theorem complements : ((List.range 128).all fun s =>
    point (127-s) == neg (point s)) = true := by decide +kernel

def cyclic (a b : C) : List Vec :=
  [a,a.neg].flatMap fun p => [b,b.neg].flatMap fun q =>
    [⟨O,p,q⟩,⟨q,O,p⟩,⟨p,q,O⟩]

def corners : List Vec := [T,T.neg].flatMap fun x => [T,T.neg].flatMap fun y =>
  [T,T.neg].map fun z => ⟨x,y,z⟩
def alternate : List Vec := corners.filter (fun p => p.x.b * p.y.b * p.z.b > 0)

def realizes (ids : List Nat) (target : List Vec) : Bool :=
  let ps := ids.map point
  ids.all (fun i => 0 < i && i < 128) && ps.length == target.length &&
  ps.eraseDups.length == ps.length && target.all ps.contains && ps.all target.contains

def ico := [10,18,34,36,40,54,73,87,91,93,109,117]
def dode := [2,8,22,26,32,38,42,44,50,52,75,77,83,85,89,95,101,105,119,125]
def cube := [22,26,38,42,85,89,101,105]
def tetra := [26,38,85,105]
def octa := [63,15,29,64,112,98]

theorem four : realizes tetra alternate = true := by decide +kernel
theorem eight : realizes cube corners = true := by decide +kernel
theorem twelve : realizes ico (cyclic T (T.add X)) = true := by decide +kernel
theorem twenty : realizes dode (corners ++ cyclic (T.add X) X) = true := by decide +kernel

def u : Vec := ⟨X,K,L⟩
def v : Vec := ⟨X.neg,K,L⟩
def w : Vec := ⟨O,K.add (T.sub X),L.add T⟩

theorem six : realizes octa [u,v,w,neg u,neg v,neg w] = true := by decide +kernel
theorem orthogonal : dot u v = O ∧ dot v w = O ∧ dot w u = O := by decide +kernel
theorem common_radius : dot u u = ⟨18,0,0,0⟩ ∧ dot v v = dot u u ∧
    dot w w = dot u u := by decide +kernel
theorem nesting : tetra.all cube.contains = true ∧ cube.all dode.contains = true ∧
    (ico ++ dode ++ cube ++ tetra ++ octa).eraseDups.length = 38 := by decide +kernel
theorem split_only_for_six :
    (ico ++ dode ++ cube ++ tetra).all (fun i => i.testBit 0 == i.testBit 6) = true ∧
    octa.all (fun i => i.testBit 0 != i.testBit 6) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem distinct_words : ((List.range 128).map point).eraseDups.length = 128 := by
  decide +kernel

end Seven
