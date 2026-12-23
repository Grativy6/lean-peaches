import NewPairs
namespace Window.Witness
open Window.Roots Window.Difference

-- k is the allowance, u and v the floor binary logarithms of the two
-- rows. The rows agree in a low bits. The later count supplies at least
-- (e+1)*v - cost k zeros. An actual hit has e=k-1.
def entry (k : ℕ) := perStep k + 2
def base (u d L : ℕ) := d*(u+3)+L+3

-- m diagonal orders, degree bound d, L input bits per coefficient,
-- j spare coefficients. Use the order j+k-1 to guarantee a survivor.
structure Fits (k e u a v m j d L : ℕ) : Prop where
  positive : 0<m
  room : 2*(d+1)=k*m+j
  pigeon : k*m*(entry k*(d+1)+2)<j*L
  later : base u d L+cost k ≤ e*v
  shared : base u d L+v+a*(j+(k-1)) ≤ a*m

def Possible (k e u a v : ℕ) := ∃ m j d L, Fits k e u a v m j d L

def price (k u p q : ℕ) := (k*q+p)*(p*(u+3)+entry k*k*q)
def Gain (k e u a p q : ℕ) :=
  (e+1)*price k u p q + e*a*(2*p*p) < e*a*(2*q*p)

def lead (e u a : ℕ) := (e+1)*(u+3)+2*e*a
def bill (k e u : ℕ) := (e+1)*k*(u+3+entry k)
def linearPart (k e u a : ℕ) := 2*e*a - bill k e u
def fixedPart (k e : ℕ) := (e+1)*entry k*k^2
def Pass (k e u a : ℕ) :=
  4*lead e u a*fixedPart k e < linearPart k e u a ^ 2

instance (k e u a : ℕ) : Decidable (Pass k e u a) := by unfold Pass;infer_instance

theorem gain_expanded (k e u a p q : ℕ) : Gain k e u a p q ↔
    lead e u a * p^2 + bill k e u * p*q + fixedPart k e*q^2 < 2*e*a*p*q := by
  unfold Gain lead bill fixedPart price
  ring_nf

theorem gain_pos {k e u a p q : ℕ} (g : Gain k e u a p q) : 0<p ∧ p<q := by
  have lt : e*a*(2*p*p)<e*a*(2*q*p) :=
    lt_of_le_of_lt (Nat.le_add_left _ _) g
  have a := Nat.lt_of_mul_lt_mul_left lt
  have b := Nat.lt_of_mul_lt_mul_right a
  constructor
  · by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero] at a
    omega
  · omega

theorem gain_reduced (k e u a p q : ℕ) : Gain k e u a p q ↔
    lead e u a*p^2 + fixedPart k e*q^2 < linearPart k e u a*p*q := by
  rw [gain_expanded,linearPart,Nat.sub_mul,Nat.sub_mul]
  omega

theorem pass_of_gain {k e u a p q : ℕ} (g : Gain k e u a p q) : Pass k e u a := by
  rw [gain_reduced] at g
  let A := lead e u a
  let B := linearPart k e u a
  let C := fixedPart k e
  have pos : 0<A := by unfold A lead;positivity
  change A*p^2+C*q^2 < B*p*q at g
  have m := Nat.mul_lt_mul_of_pos_left g (by omega : 0<4*A)
  have low : 2*(2*A*p)*(B*q) ≤ (2*A*p)^2+(B*q)^2 := by nlinarith [sq_nonneg ((2:ℤ)*A*p-B*q)]
  have t : (4*A*C)*q^2 < B^2*q^2 := by nlinarith only [m,low]
  exact Nat.lt_of_mul_lt_mul_right t

theorem peak {k e u a : ℕ} (good : Pass k e u a) :
    Gain k e u a (linearPart k e u a) (2*lead e u a) := by
  rw [gain_reduced]
  have p : 0<lead e u a := by unfold lead;positivity
  unfold Pass at good
  have s := Nat.mul_lt_mul_of_pos_left good p
  nlinarith only [s]

theorem pass_iff_gain (k e u a : ℕ) :
    Pass k e u a ↔ ∃ p q, Gain k e u a p q :=
  ⟨fun good => ⟨_,_,peak good⟩,fun ⟨_,_,h⟩ => pass_of_gain h⟩

end Window.Witness
