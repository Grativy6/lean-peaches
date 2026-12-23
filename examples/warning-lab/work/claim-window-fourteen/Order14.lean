import BasisData14
noncomputable section
namespace Fourteen
open Polynomial Finset

-- The same coordinates have interpretations at complex and 2-adic roots.
class Allows (A : Type) [CommRing A] : Prop where
  unit : IsUnit (945:A)
instance : Allows ℂ := ⟨isUnit_iff_ne_zero.mpr (by norm_num)⟩
instance : Allows D := by
  constructor
  rw [PadicInt.isUnit_iff]
  have h : ‖((945:ℤ):D)‖ = 1 := by
    apply PadicInt.norm_intCast_eq_one_iff.mpr
    apply IsCoprime.symm
    apply Int.prime_two.coprime_iff_not_dvd.mpr
    decide
  exact_mod_cast h

variable {A : Type} [CommRing A] [Allows A]
def inv945 (A : Type) [CommRing A] [Allows A] : A :=
  ↑(Allows.unit (A:=A)).unit⁻¹
theorem inv945_id : (945:A) * inv945 A = 1 := by
  let u := (Allows.unit (A:=A)).unit
  change (u:A) * (↑u⁻¹:A) = 1
  simp

def num (u : Poly) : E :=
  E.plus (E.scale (u 0) (atoms 0))
    (E.plus (E.scale (u 1) (atoms 1))
    (E.plus (E.scale (u 2) (atoms 2))
    (E.plus (E.scale (u 3) (atoms 3))
    (E.plus (E.scale (u 4) (atoms 4))
    (E.plus (E.scale (u 5) (atoms 5))
    (E.plus (E.scale (u 6) (atoms 6))
    (E.plus (E.scale (u 7) (atoms 7))
    (E.plus (E.scale (u 8) (atoms 8))
    (E.plus (E.scale (u 9) (atoms 9))
    (E.plus (E.scale (u 10) (atoms 10))
    (E.plus (E.scale (u 11) (atoms 11))
    (E.plus (E.scale (u 12) (atoms 12))
    (E.scale (u 13) (atoms 13))))))))))))))

def see (z : A) (u : Poly) : A := inv945 A * ((num u).ev z)
def times (x y : Poly) : Poly := fun k => ∑ i, ∑ j, x i * y j * law i j k
def scalar (a : ℤ) : Poly := ![a,0,0,0,0,0,0,0,0,0,0,0,0,0]
def scale (a : ℤ) (u : Poly) : Poly := fun i => a * u i

-- This is an equality of ordinary integer coefficient vectors modulo f.
set_option maxHeartbeats 9000000 in
theorem law_ok : ∀ i j, E.mul (atoms i) (atoms j) = E.scale 945 (num (law i j)) := by
  decide +kernel

theorem unscale (z : A) (x : Poly) : 945 * see z x = (num x).ev z := by
  rw [see,←mul_assoc,inv945_id,one_mul]

theorem see_sum (z : A) (x : Poly) :
    see z x = ∑ i, (x i:A) * (inv945 A * (atoms i).ev z) := by
  unfold see num
  simp only [E.ev_plus,E.ev_scale]
  rw [sum_fourteen]
  ring

theorem see_add (z : A) (x y : Poly) :
    see z (x+y) = see z x + see z y := by
  simp only [see_sum,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

theorem see_scale (z : A) (a : ℤ) (u : Poly) : see z (scale a u) = (a:A) * see z u := by
  simp only [see_sum,scale,Int.cast_mul,mul_assoc,mul_sum]

theorem see_scalar (z : A) (a : ℤ) : see z (scalar a) = a := by
  rw [see_sum, sum_fourteen]
  simp [scalar, atoms, E.ev]
  linear_combination (a:A)*inv945_id (A:=A)

theorem see_times (z : A) (hz : f z = 0) (x y : Poly) :
    see z (times x y) = see z x * see z y := by
  have cert (i j : I) :
      see z (law i j) = (inv945 A * (atoms i).ev z)*(inv945 A * (atoms j).ev z) := by
    have key := congrArg (fun v => E.ev v z) (law_ok i j)
    simp only [E.ev_mul z hz,E.ev_scale,Int.cast_ofNat] at key
    unfold see
    calc
      _ = inv945 A * inv945 A * (945 * (num (law i j)).ev z) := by
        rw [←mul_assoc,mul_assoc (inv945 A) (inv945 A) 945,mul_comm (inv945 A) 945,inv945_id,mul_one]
      _ = _ := by rw [←key];ring
  have reduce : see z (times x y) = ∑ i, ∑ j, (x i:A) * y j * see z (law i j) := by
    rw [see_sum]
    simp only [times,Int.cast_sum,Int.cast_mul,see_sum,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring
  rw [reduce,see_sum z x,see_sum z y,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [cert]
  ring
end Fourteen
