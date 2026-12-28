import FirstFailure

/- Use the actual dyadic branch, Wronskian and auxiliary-polynomial
   lemmas of FirstFailure. The new payments are rounded up once on each
   input scale. -/
noncomputable section
namespace ShortRate
open Polynomial Window.K Window.Warning Window.Roots Window.Settling
open Window.Witness Window.FiniteHits Window.Slots

def need (u : ℕ) := (99*u+9)/10
def qualifies (x : ℕ) := 16 < x ∧ 2^(need x.log2) ∣ ways x 16
def base := 1048572
variable {x y u v j d m L H t lo hi : ℕ} {A B : ℤ[X]}

set_option exponentiation.threshold 1200000 in
theorem beyond (hx : qualifies x) : base ≤ x.log2 := by
  have above := hx.1
  have size : 4 ≤ x.log2 := (Nat.le_log2 (by omega : x≠0)).mpr (by omega)
  by_contra! small
  unfold base at small
  have early_x : early x := (Nat.log2_lt (by omega : x≠0)).mp small
  have cost := tight_all x (need x.log2) early_x hx.2
  unfold need at cost
  omega

theorem contains (hx : strong x) : qualifies x := by
  exact ⟨hx.1,dvd_trans (Nat.pow_dvd_pow _ (show need x.log2 ≤ 10*x.log2 by
    unfold need;omega)) hx.2⟩

theorem common (hx : qualifies x) (hy : qualifies y) (lt : x<y) (eq : x%16=y%16) :
    (2:ℤ)^(need x.log2) ∣ (y:ℤ)-x ∧ need x.log2 + 4 ≤ y.log2 := by
  have lower := hx.1
  have le := (Nat.le_log2 (by omega : y≠0)).mpr
    ((Nat.log2_self_le (by omega : x≠0)).trans lt.le)
  have lo : 2^need x.log2 ∣ ways y 16 := dvd_trans
    (Nat.pow_dvd_pow _ (show need x.log2 ≤ need y.log2 by unfold need;omega)) hy.2
  have same := shared_low (m:=4) eq hx.2 lo
  have dw := (Nat.modEq_iff_dvd' lt.le).mp same
  have small := (Nat.le_log2 (by omega : y≠0)).mpr
      ((Nat.le_of_dvd (by omega : 0<y-x) dw).trans (Nat.sub_le _ _))
  refine ⟨?_,by omega⟩
  have n := same.of_dvd (Nat.pow_dvd_pow _ (Nat.le_add_left (need x.log2) 4))
  rw [Nat.modEq_iff_dvd] at n
  exact_mod_cast n

def Bill (u v d H : ℕ) := d*(u+3)+H+(v+1)+1

theorem contradiction_of_bill (hx : qualifies x) (hy : qualifies y)
    (near : (2:ℤ)^(need x.log2) ∣ (y:ℤ)-x)
    (p : Box A d (2^H)) (q : Box B d (2^H)) (diag : Diagonal (cleared 16) m A B)
    (ne : (hasseDeriv j (A+C (y:ℤ)*B)).eval (x:ℤ) ≠ 0)
    (left : Bill x.log2 y.log2 d H ≤ need y.log2)
    (right : Bill x.log2 y.log2 d H ≤ need x.log2*(m-j)) : False := by
  let fee := Bill x.log2 y.log2 d H
  have enough : (2:ℤ)^fee ∣ (cleared 16).eval (y:ℤ) := by
    rw [cleared_at]
    apply dvd_mul_of_dvd_right
    have dv := dvd_trans (Nat.pow_dvd_pow 2 left) hy.2
    exact_mod_cast dv
  have low := absolute_floor ne (binary_divides diag x y j _ _ enough near right)
  have top := value_size p q x y j (lt_trans (by decide) hx.1)
  exact (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)).not_ge (low.trans top)

/-- Endpoints are in tenths. The slack in a comparison at the base
    width remains available for every larger first width. -/
def Band (lo hi m d L : ℕ) :=
  (L+13*(d+1)+2)*16*m < 2*(L*(d+1)) ∧ d<15*m ∧
  wrBits d (L+1)+2 ≤ base ∧
  100*d*base + 100*(3*d+L+3) ≤ 89*lo*base ∧
  (10*d+hi)*base + 10*(3*d+L+3) ≤ 99*(m-1)*base

instance (lo hi m d L : ℕ) : Decidable (Band lo hi m d L) := by
  unfold Band
  infer_instance

theorem widen {a b c : ℕ} (charge : a*base+b ≤ c*base) (late : base ≤ u) :
    a*u+b ≤ c*u := by
  have le := Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans charge)
    (show 0 < base by decide)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le late
  rw [Nat.mul_add,Nat.mul_add]
  have := Nat.mul_le_mul_right w le
  omega

theorem price (table : Band lo hi m d L) (large : base ≤ u)
    (lower : lo*u ≤ 10*v) (upper : 10*v < hi*u) (le : j≤1) :
    Bill u v d (L+1) ≤ need v ∧ Bill u v d (L+1) ≤ need u * (m-j) := by
  have l := widen table.2.2.2.1 large
  have r := widen table.2.2.2.2 large
  have rate : 99*u ≤ 10*need u := by unfold need;omega
  have top := Nat.mul_le_mul_right (m-1) rate
  have go : 99*v ≤ 10*need v := by unfold need;omega
  unfold Bill
  constructor
  · nlinarith only [l,lower,go]
  · apply le_trans _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left le m))
    nlinarith only [upper,r,top]

end ShortRate
