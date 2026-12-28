namespace PairLines
abbrev I := Int
abbrev Point := Int × Int
abbrev Line := Int × Int × Int
def point (x y : Int) : Point := (x,y)
def line (a b c : Int) : Line := (a,b,c)
def x (p : Point) := p.1
def y (p : Point) := p.2
def a (l : Line) := l.1
def b (l : Line) := l.2.1
def c (l : Line) := l.2.2
def choose (i j : Int) (l r : Line) := if i=j then l else r

def lineOf (p q : Point) :=
  choose (x p) (x q) (line 1 0 (0-2*x p))
   (line (y p-y q) (x q-x p) (2*(x p*y q-x q*y p)))

def through (l : Line) (p : Point) :=
  a l*(2*x p) + b l*(2*y p) + c l

def qA (l r : Line) :=
  a l*a r

def qB (l r : Line) :=
  a l*b r+b l*a r

def qC (l r : Line) :=
  b l*b r

def qD (l r : Line) :=
  a l*c r+c l*a r

def qE (l r : Line) :=
  b l*c r+c l*b r

def qF (l r : Line) :=
  c l*c r

def quadratic (l r : Line) (p : Point) :=
  qA l r*(2*x p)*(2*x p)+qB l r*(2*x p)*(2*y p)+qC l r*(2*y p)*(2*y p) +
    qD l r*(2*x p)+qE l r*(2*y p)+qF l r

def test (l r : Line) :=
  qA l r*qE l r*qE l r - qB l r*qD l r*qE l r + qC l r*qD l r*qD l r +
    (qB l r*qB l r-4*qA l r*qC l r)*qF l r

def Actual (l : Line) := a l≠0 ∨ b l≠0
def Live (l r : Line) := qA l r≠0 ∨ qB l r≠0 ∨ qC l r≠0

theorem line_law (p q : Point) :
    Actual (lineOf p q) ∧ through (lineOf p q) p=0 ∧ through (lineOf p q) q=0 := by
  unfold Actual through lineOf choose
  split <;> simp only [line,a,b,c] <;> grind

theorem product_law (l r : Line) (p : Point) :
    quadratic l r p = through l p * through r p := by
  unfold quadratic through qA qB qC qD qE qF;grind

theorem singular_law (l r : Line) : test l r = 0 := by
  unfold test qA qB qC qD qE qF;grind

theorem nonzero_law (l r : Line) (p : Actual l) (q : Actual r) : Live l r := by
  unfold Actual at p q
  unfold Live qA qB qC
  by_cases u : a l = 0
  · have v : b l ≠ 0 := by grind
    by_cases w : a r=0
    · have h : b r ≠ 0 := by grind
      exact .inr (.inr (Int.mul_ne_zero v h))
    exact .inr (.inl (by rw [u,Int.zero_mul,Int.zero_add];exact Int.mul_ne_zero v w))
  by_cases w : a r=0
  · have h : b r ≠ 0 := by grind
    exact .inr (.inl (by rw [w,Int.mul_zero,Int.add_zero];exact Int.mul_ne_zero u h))
  exact .inl (Int.mul_ne_zero u w)

theorem four_law (p q r s : Point) :
    ∃ l m : Line, Live l m ∧ test l m = 0 ∧ quadratic l m p=0 ∧
      quadratic l m q=0 ∧ quadratic l m r=0 ∧ quadratic l m s=0 := by
  obtain ⟨ok,v,w⟩ := line_law p q
  obtain ⟨ok2,j,k⟩ := line_law r s
  refine ⟨lineOf p q,lineOf r s,nonzero_law _ _ ok ok2,singular_law _ _,?_,?_,?_,?_⟩
  all_goals rw [product_law];grind
end PairLines
