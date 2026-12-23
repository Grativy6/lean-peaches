import LongWalk

/- The four coefficient layers are stored independently of the input
   width. All numerical fields have separate checks below. -/
namespace Stripes.Group3

structure Route where
  b : ℕ
  i : ℕ
  w : ℕ
  r : ℕ
  q : ℕ
  fac : ℕ
  extra : ℕ
  d : ℕ
  bits : ℕ
  scale : ℤ
  f : ℤ
  a : ℤ
  g : ℤ
  k : ℤ
  h0 : ℤ
  h2 : ℤ
  h4 : ℤ
  c : ℤ
  A : ℤ
  B : ℤ
  C : ℤ
  bound : ℤ
  square : ℤ
  residue : ℤ
  root : ℕ
  deriving Repr

namespace Route
variable (p : Route)

def D := p.a*p.g-p.f*p.k
def gap : ℕ := 2^p.q-p.r
def base (v : ℤ) := p.f+p.a*v^2
def pair (l v : ℤ) := p.base v+l*v*(p.g+p.k*v^2)
def layer (x : ℤ) := p.h0+p.h2*x+p.h4*x^2
def amount (l v : ℤ) := p.scale*p.pair l v+l^2*p.layer (v^2)
def total (l v : ℤ) := p.A*v^2+p.B*l*v+p.C

/-- Width-independent prerequisites for the error budget. -/
structure Shape : Prop where
  side : p.b ≤ 1
  first : 8 ≤ p.i
  last : p.i ≤ 15
  lo : 1 ≤ p.w
  hi : p.w ≤ 3
  nz : 0 < p.r
  odd : Odd p.r
  rate : 8 ≤ p.q
  small : p.q ≤ p.i
  row : 1+p.b*p.i=2^(p.i-p.q)*p.r
  limit : 2*p.w < p.gap
  factor : 2^p.fac ∣ (p.i-2).factorial
  enough : p.i+p.fac ≤ 28
  gain : 2^p.extra ∣ p.i-1
  spare : p.extra ≤ 28
  which : p.b=0 ∨ p.extra=0
  norm : p.d ≤ 29
  depth : p.bits ≤ 52
  width : p.d+p.bits ≤ 12+p.q+p.i+p.fac+p.extra+28

/-- The three rows below check the coefficients of L², L³ and L⁴.
    The lower powers vanish exactly. -/
def expansion :=
  let P := mainTerms p.b p.i (2^p.q) p.r p.w
  P.constant=0 ∧ P.x=0 ∧
  4*P.y=2^p.d*p.scale*p.f ∧ 4*P.xx=2^p.d*p.scale*p.a ∧
  8*P.xy=2^p.d*p.scale*p.g ∧ 8*P.xxx=2^p.d*p.scale*p.k ∧
  16*P.yy=2^p.d*p.h0 ∧ 16*P.xxy=2^p.d*p.h2 ∧ 16*P.xxxx=2^p.d*p.h4

structure Bounds : Prop where
  norm : ¬2 ∣ p.scale
  odd : ¬2 ∣ p.a
  divisor : ¬2 ∣ p.c
  normA : p.c*p.A=p.a^2
  normB : p.c*p.B=p.D
  normC : p.c*p.C=p.a*p.f
  posA : 0 < p.A
  posB : 0 < p.B
  posC : 0 < p.C
  posR : 0 < p.residue
  ltR : p.residue < 2^p.bits
  excludes : p.bound < p.residue
  cap : p.A*p.w^2+p.B*p.w*p.gap < (p.bound+1)*(p.gap:ℤ)^2
  small : p.C*p.gap^2 < (2:ℤ)^120
  u2 : 2^p.bits ∣ p.f+p.a*p.square
  target : 2^p.bits ∣ p.scale*p.a*p.c*p.residue+
    p.a^2*p.layer p.square-p.scale*p.D*p.k*p.square

/-- For the short range, one root suffices up to sign and a free top bit. -/
def shortCheck (m : ℕ) : Prop :=
  let l := 2^(m-3)
  let step := 2^(m-4)
  let test := fun v : ℕ =>
    v*p.gap ≥ p.w*l ∨ ¬(l:ℤ)^2 ∣ p.pair l v
  test (p.root%step) ∧ test (step-p.root%step)

structure Small : Prop where
  odd : Odd p.root
  root_ok : (2:ℤ)^76 ∣ p.base p.root
  checks : ∀ j : Fin 52, p.shortCheck (28+j.val)

structure Valid : Prop where
  shape : p.Shape
  coeff : p.expansion
  price : p.Bounds
  short : p.Small

end Route
end Stripes.Group3
