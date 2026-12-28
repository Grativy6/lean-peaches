import SevenDesk

/- Repeated binary coordinates give actual squared-distance examples.
   The seven counts stand for A, B, C, D, AB, AC, AD versus the complement. -/
namespace CutPairs
open SevenDesk SevenDesk.Site

structure Cuts where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  u : ℤ
  v : ℤ
  w : ℤ

def sound (t : Cuts) :=
  0≤t.a ∧ 0≤t.b ∧ 0≤t.c ∧ 0≤t.d ∧ 0≤t.u ∧ 0≤t.v ∧ 0≤t.w

def shape (t : Cuts) : Row :=
  packet (t.a+t.b+t.v+t.w) (t.a+t.c+t.u+t.w) (t.a+t.d+t.u+t.v)
    (t.b+t.c+t.u+t.v) (t.b+t.d+t.u+t.w) (t.c+t.d+t.v+t.w)
    (t.a+t.b+t.c+t.d+4*t.u)

def direct (t : Cuts) (a b c d : ℤ) :=
  t.a*a^2+t.b*b^2+t.c*c^2+t.d*d^2+t.u*(a+b)^2+t.v*(a+c)^2+t.w*(a+d)^2

def realized (y : Row) := ∃ t, sound t ∧ shape t=y

theorem balanced (t : Cuts) : total (shape t)=0 := by
  unfold total shape packet vec
  ring

theorem physical (t : Cuts) (a b c d : ℤ) (h : a+b+c+d=0) :
    read (mark a b c d) (shape t) = direct t a b c d := by
  rw [show d= -(a+b+c) by omega]
  unfold SevenDesk.read total mark shape packet vec direct
  ring

-- Raises the indicated signed edge by 14. Balance adjusts P.
def change : Site → Cuts
  | ab => ⟨7,7,0,0,-7,0,0⟩
  | ac => ⟨-7,0,-7,0,0,7,0⟩
  | ad => ⟨-7,0,0,-7,0,0,7⟩
  | bc => ⟨0,-7,-7,0,0,0,7⟩
  | bd => ⟨0,-7,0,-7,0,7,0⟩
  | cd => ⟨0,0,7,7,-7,0,0⟩
  | p => ⟨0,0,0,0,0,0,0⟩

def add (r t : Cuts) : Cuts :=
  ⟨r.a+t.a,r.b+t.b,r.c+t.c,r.d+t.d,r.u+t.u,r.v+t.v,r.w+t.w⟩
def sub (r t : Cuts) : Cuts :=
  ⟨r.a-t.a,r.b-t.b,r.c-t.c,r.d-t.d,r.u-t.u,r.v-t.v,r.w-t.w⟩

def porch (i j : Site) : Cuts :=
  ⟨21,21,393-2*(protocol true j-protocol true i),21,21,21,21⟩
def dust (i j : Site) := add (sub (porch i j) (change i)) (change j)
def raw (i j : Site) := bump (shape (porch i j)) i (-14)

theorem table (i j : Site) :
    sound (porch i j) ∧ sound (dust i j) ∧
    read (protocol false) (shape (porch i j))=read (protocol true) (shape (dust i j)) := by
  cases i <;> cases j <;> unfold sound <;> decide +kernel

theorem adjust (t : Cuts) (i j : Site) :
    shape (add (sub t (change i)) (change j)) = bump (bump (shape t) i (-14)) j 14 := by
  funext k
  have plus (r : Cuts) (s : Site) :
      shape (add r (change s)) k = shape r k +
        (if k=s then 14 else 0) - (if k=p then 14 else 0) := by
    cases k <;> cases s <;> simp [shape,packet,vec,add,change] <;> omega
  have rest : add (sub t (change i)) (change i)=t := by
    cases t
    simp [add,sub]
  have back := plus (sub t (change i)) i
  rw [rest] at back
  rw [plus]
  unfold bump
  split_ifs at * <;> omega

lemma off (t : Row) (i : Site) (d : ℤ) : away t (bump t i d) i := by
  intro j ne
  simp [bump,ne]

theorem rivals (i j : Site) :
    let y := shape (porch i j)
    let z := shape (dust i j)
    let x := raw i j
    let q := read (protocol false) y
    realized y ∧ realized z ∧ possible x q false y ∧ possible x q true z ∧
    (y=z → i=j) ∧ ∀ g, read g y=read g z ↔ g i=g j := by
  dsimp only
  obtain ⟨a,b,c⟩ := table i j
  have e : shape (dust i j) = bump (raw i j) j 14 := adjust _ _ _
  refine ⟨⟨_,a,rfl⟩,⟨_,b,rfl⟩,⟨balanced _,Or.inr ⟨rfl,i,?_⟩⟩,
    ⟨balanced _,Or.inr ⟨c,j,?_⟩⟩,?_,?_⟩
  · intro k ne
    exact (off _ _ _ _ ne).symm
  · rw [e]
    exact off _ _ _
  · intro same
    by_contra ne
    have test := congrFun (same.trans e) i
    simp [raw,bump,ne] at test
  · intro g
    rw [e,price,raw,price]
    omega

def protects (g : Row) := ∀ x q b c y z,
    realized y → realized z → possible x q b y → possible x q c z →
    read g y=read g z → geometry y z

theorem exactly (g : Row) : protects g ↔ apart g := by
  constructor
  · intro solve i j eq
    obtain ⟨y,z,a,b,tie,answer⟩ := rivals i j
    exact tie (agreement a.1 b.1 (solve _ _ _ _ _ _ y z a b ((answer g).mpr eq)))
  · intro h _ _ _ _ _ _ _ _ a b eq
    rw [match_check h a b (fun _ => eq)]
    exact fun _ _ => rfl

end CutPairs
