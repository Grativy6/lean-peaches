import Anchor
import OddCycle
namespace Window.Menu
open Window.K Window.Binary Window.Fold

structure Room (k a p : ℕ) where
  low : k ≤ a
  pos : 0 < p
  D : ℕ
  unit : ℕ
  price : 0 < D
  factor : slope a k=D*unit
  primeTo : Nat.Coprime unit p

theorem inverse_of {u p : ℕ} (h : Nat.Coprime u p) :
    (Nat.gcdA u p)*(u:ℤ) ≡ 1 [ZMOD (p:ℤ)] := by
  have t := Nat.gcd_eq_gcd_ab u p
  rw [h.gcd_eq_one,Nat.cast_one] at t
  rw [Int.modEq_iff_dvd,t,mul_comm (Nat.gcdA u p),add_sub_cancel_left]
  exact dvd_mul_right _ _

namespace Room

variable {k a p : ℕ} (r : Room k a p)

def step := factorial k*r.D*p
def fee := r.D^2*p
def inv := Nat.gcdA r.unit p

def update (t : ℤ) : ℤ :=
  r.unit*t+p*(factorial k*rest 0 (r.step*t) (coeffs a k)*t^2)

theorem movable : Near p r.unit r.inv r.update := by
  refine ⟨inverse_of r.primeTo,0,fun t => factorial k*rest 0 (r.step*t) (coeffs a k)*t^2,?_,?_⟩
  · intro q x y e
    exact ((stable_rest _ _ (e.mul_left (r.step:ℤ))).mul_left _).mul (e.pow 2)
  · intro x;rw [update,zero_add]

theorem paid : 0<r.fee := Nat.mul_pos (Nat.pow_pos r.price) r.pos

theorem exact_update (t : ℕ) :
    (ways (a+r.step*t) k:ℤ) = ways a k+r.fee*r.update t := by
  have m := around a k (r.step*t) r.low
  have nz : (factorial k:ℤ)≠0 := by exact_mod_cast (Window.Binary.factorial_pos k).ne'
  apply mul_left_cancel₀ nz
  rw [m,r.factor,update,step,fee]
  push_cast
  ring

def ask (y : ℕ) := ((y:ℤ)-ways a k)/r.fee
def guess (y d : ℕ) : ℤ := solve r.inv r.update (r.ask y) d
def index (y d : ℕ) := (r.guess y d%(p:ℤ)^d).toNat
def row (y d : ℕ) := a+r.step*r.index y d

theorem index_eq (y d : ℕ) :
    (r.index y d:ℤ) ≡ r.guess y d [ZMOD (p:ℤ)^d] := by
  have pos : (0:ℤ)<p := by exact_mod_cast r.pos
  rw [index,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact Int.emod_emod _ _

theorem solution (y d : ℕ) :
    r.update (r.index y d) ≡ r.ask y [ZMOD (p:ℤ)^d] :=
  (r.movable.stable (r.index_eq y d)).trans (r.movable.solves _ _)

theorem hits {y : ℕ} (e : y ≡ ways a k [MOD r.fee]) (d : ℕ) :
    ways (r.row y d) k ≡ y [MOD p^d] := by
  have dv := Nat.modEq_iff_dvd.mp e.symm
  have back : (ways a k:ℤ)+r.fee*r.ask y=y := by
    rw [ask,Int.mul_ediv_cancel' dv,add_sub_cancel]
  rw [←Int.natCast_modEq_iff,row,exact_update,Nat.cast_pow]
  exact ((r.solution y d).mul_left (r.fee:ℤ) |>.add_left (ways a k:ℤ)).trans (by rw [back])

theorem agrees {d j : ℕ} (le : d≤j) (y : ℕ) :
    r.row y j ≡ r.row y d [MOD p^d] := by
  have big := (r.solution y j).of_dvd (pow_dvd_pow _ le)
  have sm := (r.movable.exact _).mp (big.trans (r.solution y d).symm)
  have n : r.index y j ≡ r.index y d [MOD p^d] := Int.natCast_modEq_iff.mp (by
    rw [Nat.cast_pow];exact sm)
  exact (n.mul_left _).add_left _

end Room
end Window.Menu
