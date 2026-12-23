import Divisor
namespace Window.Turn
open Window.K Window.Warning

theorem bound_positive {k p d : ℕ} {F : Tape} {l u x y q g : ℤ}
    (power : 0<p) (pos : 0<x) (late : x<y) (step : 2≤q)
    (low : 0<l) (ordered : l≤u) (span : u≤2*l)
    (a : Inside k p d F l u x) (b : Inside k p d F l u y)
    (eq : poly k y=q^p*poly k x) (left : g ∣ value x F) (right : g ∣ value y F) :
    g ≤ value y F-q*value x F ∧ x^d*g < q*u := by
  obtain ⟨first,last⟩ := compare power pos late step ordered a b eq
  obtain ⟨p0,c⟩ := positive_gap pos late step low span first last
  have h := Int.le_of_dvd p0 (dvd_sub right (dvd_mul_of_dvd_right left q))
  exact ⟨h,(mul_le_mul_of_nonneg_left h (pow_nonneg pos.le _)).trans_lt c⟩

theorem bound_negative {k p d : ℕ} {F : Tape} {l u x y q g : ℤ}
    (power : 0<p) (pos : 0<x) (late : x<y) (step : 2≤q)
    (low : u<0) (ordered : l≤u) (span : 2*u ≤ l)
    (a : Inside k p d F l u x) (b : Inside k p d F l u y)
    (eq : poly k y=q^p*poly k x) (left : g ∣ value x F) (right : g ∣ value y F) :
    g ≤ q*value x F-value y F ∧ x^d*g < q*(-l) := by
  obtain ⟨first,last⟩ := compare power pos late step ordered a b eq
  have e : q*y^d*(-u)-x^d*(-l)<x^d*y^d*(q*value x F-value y F) := by
    linarith only [last]
  have f : x^d*y^d*(q*value x F-value y F)<q*y^d*(-l)-x^d*(-u) := by
    linarith only [first]
  have pay : 0<q*value x F-value y F ∧ x^d*(q*value x F-value y F)<q*(-l) := by
    have v := positive_gap (a:=-value x F) (b:=-value y F) (d:=d)
      (l:=-u) (u:=-l) pos late step (by omega) (by omega)
      (by linarith only [e]) (by linarith only [f])
    rwa [show -value y F-q*(-value x F)=q*value x F-value y F by ring] at v
  have h := Int.le_of_dvd pay.1 (dvd_sub (dvd_mul_of_dvd_right left q) right)
  exact ⟨h,(mul_le_mul_of_nonneg_left h (pow_nonneg pos.le _)).trans_lt pay.2⟩

theorem ratio_scale {k p n m : ℕ} (lo : 0<k) (later : n<m)
    (a : Extra n k) (b : Extra m k)
    (same : (ways n k).log2%p=(ways m k).log2%p) :
    ∃ g : ℕ, 0<g ∧ (ways m k).log2=(ways n k).log2+p*g ∧
      poly k (shift k m)=((2:ℤ)^g)^p*poly k (shift k n) := by
  obtain ⟨_,u,left⟩ := (power_iff _ _).mp a
  obtain ⟨_,v,right⟩ := (power_iff _ _).mp b
  rw [left,right,Nat.log2_two_pow,Nat.log2_two_pow] at same ⊢
  obtain ⟨g,p',eq⟩ := factor (exponent_grows lo later left right) same
  exact ⟨g,p',eq,scaled_equal left right eq⟩

theorem two {g : ℕ} (h : 0<g) : 2≤(2:ℤ)^g :=
  by simpa using pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 1≤g from h)

end Window.Turn
