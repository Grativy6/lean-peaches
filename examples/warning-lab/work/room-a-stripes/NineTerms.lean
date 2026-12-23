import LongOpening

/- Keep exactly the monomials of weight at most four, where the
   weights of X and Y are one and two. All coefficients are integers.
   Read X as t*v and Y as t², with t=2^(m-2). -/
noncomputable section
namespace Stripes.Group3

structure Terms where
  constant : ℤ
  x : ℤ
  y : ℤ
  xx : ℤ
  xy : ℤ
  xxx : ℤ
  yy : ℤ
  xxy : ℤ
  xxxx : ℤ
  deriving DecidableEq, Repr

namespace Terms

def val (p : Terms) (t v : ℤ) : ℤ :=
  p.constant+t*v*p.x+t^2*(p.y+p.xx*v^2)+t^3*(p.xy*v+p.xxx*v^3)+
    t^4*(p.yy+p.xxy*v^2+p.xxxx*v^4)

def plus (p q : Terms) : Terms :=
  ⟨p.constant+q.constant,p.x+q.x,p.y+q.y,p.xx+q.xx,p.xy+q.xy,
    p.xxx+q.xxx,p.yy+q.yy,p.xxy+q.xxy,p.xxxx+q.xxxx⟩

def times (a b c : ℤ) (p : Terms) : Terms :=
  ⟨a*p.constant,a*p.x+b*p.constant,a*p.y+c*p.constant,a*p.xx+b*p.x,
    a*p.xy+b*p.y+c*p.x,a*p.xxx+b*p.xx,a*p.yy+c*p.y,
    a*p.xxy+b*p.xy+c*p.xx,a*p.xxxx+b*p.xxx⟩

def agrees (p : Terms) (t v : ℤ) (x : ℚ) : Prop :=
  ∃ e : ℤ, x=(p.val t v:ℚ)+(t:ℚ)^5*e

variable {t v : ℤ} {p q : Terms} {x y : ℚ}

theorem add_ok (hp : p.agrees t v x) (hq : q.agrees t v y) :
    (p.plus q).agrees t v (x+y) := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  refine ⟨a+b,?_⟩
  unfold plus val
  dsimp only
  push_cast
  ring

theorem scale_ok (hp : p.agrees t v x) (a b c : ℤ) :
    (p.times a b c).agrees t v ((a+b*(t:ℚ)*v+c*(t:ℚ)^2)*x) := by
  obtain ⟨e,rfl⟩ := hp
  refine ⟨(a+b*t*v+c*t^2)*e+
    (b*v+c*t)*(p.yy+p.xxy*v^2+p.xxxx*v^4)+c*(p.xy*v+p.xxx*v^3),?_⟩
  unfold times val
  dsimp only
  push_cast
  ring

end Terms

def weightZ (g t v : ℤ) := 4*g*t*v
def weightN (r w t v : ℤ) := 4*r*t*v+2*w*t^2

def initial (g r w : ℤ) : Terms :=
  ⟨1,8*g,0,8*g*(4*g-4*r),-16*g*w,
    4*g*(-302285449*8*r^2+8*g*(4*r+4*g)-3898763*g*(4*r)),
    0,4*g*(-302285449*(4*r)*(2*w)+8*g*(2*w)-3898763*g*(2*w)),0⟩

def beginPair (g r w : ℤ) : Terms × Terms :=
  (⟨0,4*g,0,0,0,0,0,0,0⟩,initial g r w)

def advance (g r w : ℤ) (j : ℕ) (p : Terms × Terms) : Terms × Terms :=
  (p.1.times (j+1) (4*g) 0, p.1.plus (p.2.times (2*((j:ℤ)-1)) (8*(g-r)) (-4*w)))

def stages (g r w : ℤ) : ℕ → Terms × Terms
  | 0 => beginPair g r w
  | j+1 => advance g r w j (stages g r w j)

def mainTerms (b i : ℕ) (g r w : ℤ) : Terms :=
  let p := stages g r w i
  if b=0 then p.1.plus (p.2.times ((i:ℤ)-1) (4*(g-r)) (-2*w)) else p.2

end Stripes.Group3
