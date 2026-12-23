import Bill
import Nonvanishing
import Divisibility
import Neighbours

noncomputable section
namespace Window.FiniteHits
open Polynomial Window.K Window.Warning Window.Settling

theorem choose_scale (k u v : ℕ) (pu : 0<u) (large : (32+k+1)*(32*u) ≤ v) :
    ∃ t : ℕ, 32 ≤ t ∧ k+1 ≤ t ∧ 32*t*u ≤ v ∧ v+1 ≤ 33*t*u := by
  have p : 0<32*u := by omega
  let t := v/(32*u)
  have floor : 32+k+1 ≤ t := (Nat.le_div_iff_mul_le p).mpr large
  refine ⟨t,by omega,by omega,?_,?_⟩
  · rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ _
  · have e : v < (t+1)*(32*u) := by
      exact lt_of_not_ge fun le =>
        (Nat.lt_succ_self t).not_ge ((Nat.le_div_iff_mul_le p).mpr le)
    have pay := Nat.mul_le_mul_right u (by omega : 32≤t)
    nlinarith

theorem final_twos {a C k u t v : ℕ} (paid : a+C=k*u) (pos : 0<t) (floor : 32*t*u≤v)
    (cost : Difference.cost k ≤ C) : 29*t*a+Difference.cost k ≤ k*v := by
  calc
    _ ≤ 32*t*(a+C) := by
      have p := Nat.le_mul_of_pos_left C pos
      nlinarith
    _ = k*(32*t*u) := by rw [paid];ring
    _ ≤ _ := Nat.mul_le_mul_left k floor

-- Compare two large hits in the same residue class. The auxiliary pair
-- can depend on t, which is chosen only after seeing both hits.
theorem incompatible {k t H C a x y : ℕ} {z : D} {A B : ℤ[X]}
    (h : Accumulates k z) (hk : 3≤k) (hx : Extra x k) (hy : Extra y k)
    (big : 29*C+3*(16*k+1)+H+1 ≤ x.log2)
    (cost : Difference.cost k ≤ C) (paid : a+C=k*x.log2)
    (agree : (2:ℤ)^a ∣ (y:ℤ)-x)
    (pt : 0<t) (large : k+1 ≤ t) (floor : 32*t*x.log2 ≤ y.log2)
    (up : y.log2+1 ≤ 33*t*x.log2)
    (sa : Box A ((16*k+1)*t) (2^(H*t))) (sb : Box B ((16*k+1)*t) (2^(H*t)))
    (nz : A≠0 ∨ B≠0) (diag : Diagonal (cleared k) (32*t) A B) : False := by
  obtain ⟨lt,b,e⟩ := (power_iff _ _).mp hx
  have out : (cleared k).eval (x:ℤ) ≠ 0 := by
    rw [cleared_at,e]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k) (by positivity)
  obtain ⟨short,room⟩ := scale_room hk pt
  obtain ⟨r,le,n⟩ := nonvanishing h (by omega) (by omega) diag nz sa.deg sb.deg
    short room x y out
  have cut : 29*t*a ≤ a*(32*t-r) := by
    rw [Nat.mul_comm _ a]
    exact Nat.mul_le_mul_left a (by omega)
  have dv := binary_divides diag x y r (29*t*a) a
    (hit_size hy (final_twos paid pt floor cost)) agree cut
  have bot := absolute_floor n dv
  have top := value_size sa sb x y r (by omega)
  exact (Nat.pow_lt_pow_right (by decide : 1<2) (strict_bill hk pt up big paid)).not_ge
    (bot.trans top)

end Window.FiniteHits
