import IntervalPairs
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

variable {k A H M J d x y i j u v : ℕ}

def depthAt (M d : ℕ) := (M-1)/d

/-- A factor pair whose product lies in [M-J,M). Both factors exceed J. -/
structure Near (M J d : ℕ) : Prop where
  wide : J<d
  low : d≤depthAt M d
  fits : M≤d*depthAt M d+J
  below : d*depthAt M d<M

theorem at_most_one (dgt : J<d) (left : M≤d*v+J)
    (right : d*v<M) : depthAt M d=v := by
  have pos : 0<d := by omega
  unfold depthAt
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,mul_comm v]
    omega
  rw [Nat.le_div_iff_mul_le pos,mul_comm v]
  omega

theorem down (p : Near M J x) (q : Near M J y) (lt : x<y) :
    depthAt M y<depthAt M x := by
  by_contra! bad
  have u := Nat.mul_le_mul lt bad
  rw [Nat.succ_mul] at u
  have := p.wide
  have := p.low
  have := p.fits
  have := q.below
  omega

theorem shape (scale : M≤(A*k)*(A*k)) (outer : k/128<x) :
    depthAt M x ≤ (16384*A^2)*x := by
  have pos : 0<x := by omega
  have lo : k≤128*x := by omega
  have b : (A*k)*(A*k) ≤ (16384*A^2*x)*x := by
    have h := Nat.mul_le_mul_left A lo
    exact (Nat.mul_le_mul h h).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_right _ pos
  exact (Nat.div_mul_le_self (M-1) x).trans
    ((Nat.sub_le ..).trans (scale.trans b))

def move (A : ℕ) := 128*A
def fall (A : ℕ) := move A*(16384*A^2)

theorem small_fall (scale : M≤(A*k)*(A*k)) (outer : k/128<x)
    (p : Near M J x) (q : Near M J y) (lt : x<y) (close : y-x≤move A) :
    depthAt M x-depthAt M y ≤ fall A := by
  have dec := down p q lt
  have delta : y*depthAt M y ≤ (x+move A)*depthAt M y :=
    Nat.mul_le_mul_right _ (by omega)
  rw [add_mul] at delta
  have l : move A*depthAt M y ≤ fall A*x :=
    (Nat.mul_le_mul_left _ (dec.le.trans (shape scale outer))).trans_eq
      (by rw [fall,mul_assoc (move A)])
  have px := p.below
  have left := q.fits
  have w := p.wide
  by_contra! too
  have m : (fall A+1)*x≤(depthAt M x-depthAt M y)*x := Nat.mul_le_mul_right _ too
  rw [Nat.succ_mul,Nat.sub_mul,mul_comm (depthAt M x),mul_comm (depthAt M y)] at m
  omega

def displacement (M J x y : ℕ) := y*depthAt M y+J-x*depthAt M x

theorem move_cost (p : Near M J x) (q : Near M J y) :
    displacement M J x y < 2*J := by
  have := p.fits
  have := p.below
  have := q.below
  unfold displacement;omega

theorem balance (p : Near M J x) (q : Near M J y) (lt : x<y) :
    displacement M J x y+y*(depthAt M x-depthAt M y)=
      (y-x)*depthAt M x+J := by
  have := p.below
  have := q.fits
  have := down p q lt
  rw [displacement,Nat.mul_sub,Nat.sub_mul]
  have := Nat.mul_le_mul_right (depthAt M x) lt.le
  have := Nat.mul_le_mul_left y (down p q lt).le
  omega

theorem unique_motion (p : Near M J x) (q : Near M J y)
    (r : Near M J i) (s : Near M J j) (lt : x<y) (ij : i<j)
    (same : y-x=j-i)
    (change : depthAt M x-depthAt M y=depthAt M i-depthAt M j)
    (shift : displacement M J x y=displacement M J i j) : x=i := by
  have u := balance p q lt
  have v := balance r s ij
  rw [←shift,←change,←same] at v
  have higher (a : x < i) := Nat.mul_lt_mul_of_pos_left (down p r a) (by omega : 0<y-x)
  have lower (a : i<x) := Nat.mul_lt_mul_of_pos_left (down r p a) (by omega : 0<y-x)
  have forward (a : y≤j) := Nat.mul_le_mul_right (depthAt M x-depthAt M y) a
  have backward (a : j≤y) := Nat.mul_le_mul_right (depthAt M x-depthAt M y) a
  rcases lt_trichotomy x i with le|eq|ge
  · have := higher le;have := forward (by omega);omega
  · exact eq
  have := lower ge;have := backward (by omega);omega

end Window.Beyond
