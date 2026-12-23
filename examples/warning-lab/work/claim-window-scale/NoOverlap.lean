import Overlap
namespace Window.Scale
open Window.EvenRoot Window.Turn Window.K Window.Warning

theorem impossible {m d : ℕ} {x y q : ℤ} (pos : 0<m)
    (paid : start m d≤x) (le : x≤y) (twice : 2≤q)
    (poly_eq : poly (2*m) y=q^2*poly (2*m) x) (same : H m y=q*H m x) : False := by
  have charged := strict_ratio pos paid le
  have rest_eq : R m y=q^2*R m x := by
    rw [residual_value,residual_value,poly_eq,same];ring
  rw [same,rest_eq,abs_mul,abs_mul q,abs_pow,abs_of_nonneg (by omega : 0≤q)] at charged
  have qp : 0≤q := by omega
  have t := mul_le_mul_of_nonneg_right twice
    (show 0≤q*|H m x| * |R m x| from by positivity)
  linarith only [charged,t]

theorem separation {m n r b g d : ℕ} (pos : 0<m)
    (h : ways n (2*m)=2^b) (f : ways r (2*m)=2^(b+2*g)) (order : n≤r)
    (paid : Paid m d (shift (2*m) n)) (gt : 0<g) : d+credit m<g := by
  by_contra! small
  have h2 : (2:ℤ)≤2^g := by
    simpa using pow_le_pow_right₀ (by decide : (1:ℤ)≤2) gt
  have eq : poly (2*m) (shift (2*m) r) = ((2:ℤ)^g)^2*poly (2*m) (shift (2*m) n) := by
    rw [at_center,at_center,h,f]
    push_cast
    rw [pow_add,mul_comm 2 g,pow_mul];ring
  exact impossible pos paid.1 (by unfold shift;omega) h2 eq
    (coincide pos h f order paid small)

-- The even allowances use two independent exponent parities.
-- Once a row pays for d digits, another hit on the same parity
-- must begin strictly farther away than the additional grid precision.
theorem same_parity {m n r b c d : ℕ} (pos : 0<m)
    (h : ways n (2*m)=2^b) (f : ways r (2*m)=2^c) (order : n≤r)
    (paid : Paid m d (shift (2*m) n)) (gt : b<c) (par : b%2=c%2) :
    b+2*(d+credit m+1)≤c := by
  let g := (c-b)/2
  have e : c=b+2*g := by unfold g;omega
  rw [e] at f
  have res := separation pos h f order paid (by unfold g;omega)
  omega

end Window.Scale
