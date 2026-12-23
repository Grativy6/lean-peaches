import DiskPencil

noncomputable section
namespace Stripes.Lift
open Finset Polynomial

def quad (x y z : ℤ) := C x + C y*X + C z*X^2
def model (r d k : ℕ) (s : Finset ℕ) : ℤ[X] :=
  quad (Q r s ^ 2 * w k (A r)) (Q r s * (2^d * regular r s k))
    (-(2^(2*d) * second r s k))

def rest (r d k : ℕ) (s : Finset ℕ) : ℤ[X] :=
  ∑ i ∈ s, C (w k i * (den r s i)^2) * productAt r d (s.erase i)

/-- An exact second-order expansion for a single omitted factor,
    after multiplication by Q². There is no division in the identity. -/
theorem clear_one {i : ℕ} {s : Finset ℕ} (r d k : ℕ) (mem : i ∈ s) :
    C (Q r s ^ 2)*(C (w k i) * (stepX d * productAt r d (s.erase i))) =
    (C (w k i * den r s i) * C (Q r s) * stepX d -
      C (w k i * den r s i ^ 2) * stepX d ^ 2) * productAt r d s +
      stepX d ^ 3 * (C (w k i * den r s i ^ 2) * productAt r d (s.erase i)) := by
  have q : Q r s = ((A r:ℤ)-i) * den r s i := (mul_prod_erase s (fun j : ℕ => (A r:ℤ)-j) mem).symm
  have p : productAt r d s = (C ((A r:ℤ)-i)+stepX d)*productAt r d (s.erase i) :=
    (mul_prod_erase s (factorAt r d) mem).symm
  rw [p,q]
  simp only [C_mul,C_pow]
  ring

theorem clear_all (r d k : ℕ) (s : Finset ℕ) :
    C (Q r s ^ 2) *
      (∑ i ∈ s, C (w k i) * (stepX d * productAt r d (s.erase i))) =
    (C (regular r s k) * C (Q r s) * stepX d -
      C (second r s k) * stepX d ^ 2) * productAt r d s + stepX d ^ 3 * rest r d k s := by
  rw [Finset.mul_sum]
  apply Eq.trans (sum_congr rfl (fun i hi => clear_one r d k hi))
  rw [sum_add_distrib,← Finset.mul_sum,← sum_mul,sum_sub_distrib,
      ← sum_mul,← sum_mul,← sum_mul,regular,second,map_sum,map_sum]
  rfl

/-- The whole interpolation polynomial through index 2A equals a
    quadratic times the outside product, plus an explicit cubic error. -/
theorem clear_identity (r d k : ℕ) :
    C (Q r (indices r) ^ 2) * onDisk (A r) d (segment k (2*A r)) =
      model r d k (indices r) * productAt r d (indices r) +
      stepX d ^ 3 * rest r d k (indices r) := by
  rw [center_expansion,mul_add,clear_all]
  simp only [model,quad,stepX,C_mul,C_neg,C_pow,show 2*d=d+d by omega,pow_add]
  ring

end Stripes.Lift
