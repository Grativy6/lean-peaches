import OneScale
noncomputable section
namespace Window.Shorter
open Polynomial Window.FiniteHits Window.Slots Window.Settling Window.Warning Window.Difference

variable {k t u v j a x y : ℕ}

theorem overhead (ht : 2≤t) (large : start k≤u) :
    3*width k t+bits k t+2+cost k≤t*u := by
  have pay := fit ht large
  have h : width k t + cost k ≤ bits k t := by
    have p := Nat.mul_le_mul_left (width k t+1) (show k.log2+2≤Window.Roots.perStep k+2
      from by unfold Window.Roots.perStep;omega)
    have l : k≤width k t := by unfold width;nlinarith
    have b := Nat.mul_le_mul_right (k.log2+2) l
    unfold bits input cost
    nlinarith only [p,b]
  omega

def spend (k t u v : ℕ) := width k t*(u+3)+bits k t+(v+1)+1

theorem affordable (hk : 16≤k) (ht : 2≤t) (large : start k≤u)
    (saved : 29*(k*u)≤32*a) (low : 5*(t*u)≤v) (high : 2*(v+1)≤15*(t*u))
    (early : j≤t) :
    32*spend k t u v ≤ 29*(k*v) ∧ spend k t u v ≤ a*(6*t-j) := by
  have pay := overhead ht large
  have cap : 2*(spend k t u v + cost k) ≤ (8*k+17)*(t*u) := by
    unfold spend
    unfold width at pay ⊢
    nlinarith only [pay,high]
  have room := Nat.mul_le_mul_right (t*u) hk
  constructor
  · have size := Nat.mul_le_mul_left k low
    nlinarith only [cap,room,size,Nat.zero_le (cost k)]
  · apply le_trans (b:=a*(5*t)) _ (Nat.mul_le_mul_left a (by omega))
    have size := Nat.mul_le_mul_left t saved
    nlinarith only [cap,room,size,Nat.zero_le (cost k)]

-- Neither x nor y has to be an exact hit. The first row may
-- be arbitrary, and at y we use only the given trailing zeros.
theorem cannot_follow {b : ℕ} (hk : 16≤k) (px : 0<x) (xy : x<y)
    (large : start k≤x.log2) (saved : 29*(k*x.log2)≤32*a)
    (near : (2:ℤ)^a ∣ (y:ℤ)-x) (size : 29*(k*y.log2)≤32*b)
    (condition : (2:ℤ)^b ∣ (cleared k).eval (y:ℤ)) : False := by
  have pu : 0<x.log2 := by unfold start at large;omega
  have sep : a≤y.log2 := by
    have e : x ≡ y [MOD 2^a] := by rw [Nat.modEq_iff_dvd];exact_mod_cast near
    apply (Nat.le_log2 (by omega : y≠0)).mpr
    exact (Nat.le_of_dvd (by omega : 0<y-x) ((Nat.modEq_iff_dvd' xy.le).mp e)).trans
      (Nat.sub_le _ _)
  obtain ⟨t,ht,l,h⟩ := scale_choice hk pu (saved.trans (Nat.mul_le_mul_left _ sep))
  obtain ⟨A,B,p,q,ne,diag⟩ := scaled_pair hk t
  obtain ⟨i,hi,w⟩ := nonzero_value (y:=y) hk ht px large p q ne diag
  obtain ⟨first,second⟩ := affordable hk ht large saved l h hi
  have wfit : (2:ℤ)^spend k t x.log2 y.log2 ∣ (cleared k).eval (y:ℤ) :=
    dvd_trans (pow_dvd_pow _ (by omega : spend k t x.log2 y.log2 ≤ b)) condition
  have div := binary_divides diag x y i _ _ wfit near second
  have bound := (absolute_floor w div).trans (value_size p q x y i px)
  exact (Nat.pow_lt_pow_right (by decide : 1<2)
    (Nat.lt_succ_self (width k t*(x.log2+3)+bits k t+(y.log2+1)))).not_ge bound

end Window.Shorter
