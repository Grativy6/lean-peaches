namespace PairStrips
set_option maxRecDepth 16000
set_option maxHeartbeats 4800000
abbrev Num := Int
def ltN (a b : Num) : Bool := decide (a < b)
def leN (a b : Num) : Bool := decide (a ≤ b)
def bothB (a b : Bool) := a && b
abbrev Curve := Num × Num × Num × Num × Num × Num
def conic (a b c d e f : Num) : Curve := (a,b,c,d,e,f)
def aa (p : Curve) := p.1
def bb (p : Curve) := p.2.1
def cc (p : Curve) := p.2.2.1
def dd (p : Curve) := p.2.2.2.1
def ee (p : Curve) := p.2.2.2.2.1
def ff (p : Curve) := p.2.2.2.2.2

def original : Curve :=
  conic 290 (-1623) (-245) (-198825) 274110 (-131857839)

def rival : Curve :=
  conic (-284039112010000) (-1070470000000000) (-25440000000000000)
    5562383960902451800 (-16143578182700000000) (-5778266528371033500881)

def value (c : Curve) (x y z : Num) :=
  (aa c*x+bb c*y+dd c*z)*x + (cc c*y+ee c*z)*y + ff c*z*z

def polar (c : Curve) (x y u v z : Num) :=
  2*aa c*x*u + bb c*(x*v+u*y) + 2*cc c*y*v + (dd c*(x+u)+ee c*(y+v)+2*ff c*z)*z

def leftX (a m b v : Num) :=
  2*(a*v+b)+m

def rowY (m v : Num) :=
  m*(2*v+1)

def ends (c : Curve) (x y u v z : Num) :=
  bothB (ltN (value c x y z) 0) (bothB (ltN (value c u v z) 0) (ltN (polar c x y u v z) 0))

def starts (c : Curve) (x y u v z : Num) :=
  bothB (ltN 0 (value c x y z)) (bothB (ltN 0 (value c u v z)) (ltN 0 (polar c x y u v z)))

def straddles (c : Curve) (x y u v z : Num) :=
  bothB (ends c x y u v z) (starts c (x+2) y (u+2) v z)

def strip (k l h a m b : Num) :=
  bothB (ltN l h) (bothB (ltN 0 m) (bothB (ltN 0 a)
    (bothB (leN (838*(2*k*m)) (leftX a m b l))
    (bothB (leN (leftX a m b h+2) (852*(2*k*m)))
    (bothB (straddles original (leftX a m b l) (rowY m l) (leftX a m b h) (rowY m h) (2*k*m))
           (straddles rival (leftX a m b l) (rowY m l) (leftX a m b h) (rowY m h) (2*k*m)))))))

inductive Cover where
  | leaf (a m b : Num)
  | join (j : Num) (left right : Cover)

def check (k l h : Num) : Cover → Bool
  | .leaf a m b => strip k l h a m b
  | .join j first last => bothB (check k l j first) (check k (j+1) h last)

def onGrid (k u v : Num) :=
  838*(2*k) ≤ 2*u+1 ∧ 2*u+1 ≤ 852*(2*k) ∧
  (-89)*(2*k) ≤ 2*v+1 ∧ 2*v+1 ≤ (-84)*(2*k)

def aligned (k u v : Num) :=
  (value original (2*u+1) (2*v+1) (2*k) < 0 ∧ value rival (2*u+1) (2*v+1) (2*k) < 0) ∨
  (0 < value original (2*u+1) (2*v+1) (2*k) ∧ 0 < value rival (2*u+1) (2*v+1) (2*k))

def rows (k v : Num) :=
  (-86620651)*k - 1500000 ≤ 1000000*v ∧ 1000000*v ≤ (-86168726)*k + 500000
end PairStrips
