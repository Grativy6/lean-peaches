import QuarterBase
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {t x y : ℕ}

theorem phase_even (t : ℕ) : (2:R)∣phase t := by
  unfold phase;split <;> simp

theorem wave_unit (p : 1≤t) (a x y : ℕ) :
    ∃ z : R, Block.One z ∧ highWave (t+2) t x a-highWave (t+2) t y a=
      (2:R)^(2*t)*((x:R)-y)*z := by
  obtain ⟨f,_,F⟩ := wave_response (t+2) t (by omega)
  obtain ⟨g,_,G⟩ := F 1 0 (.inl le_rfl)
  obtain ⟨i,_,I⟩ := F x y (.inl le_rfl)
  obtain ⟨h,_,odd,H⟩ := harmonic_normal t
  obtain ⟨d,D⟩ := odd a
  obtain ⟨b,B⟩ := first_values p a
  obtain ⟨r,E⟩ := phase_even t
  have v := G a
  rw [B,start_wave,H,Nat.cast_one,Nat.cast_zero,sub_zero,mul_one,
    show t+2+t-2=2*t by omega,←mul_sub] at v
  have z := mul_left_cancel₀ (pow_ne_zero (2*t) two_ne) v
  refine ⟨f a+2*i a,⟨r+2*b-d-g a+i a-1,?_⟩,?_⟩
  · linear_combination -z + E - D
  · rw [I,show t+2+t-2=2*t by omega]

theorem coeff_at_odd (p : 1≤t) (a : ℕ) (oy : Odd y) :
    ∃ b : R, highWave (t+2) t y a = 2^(2*t)*(phase t + (y-1) + 4*b) := by
  obtain ⟨d,e⟩ := Block.One.ofOdd oy
  obtain ⟨b,B⟩ := first_values p a
  obtain ⟨z,⟨i,I⟩,Z⟩ := wave_unit p a y 1
  rw [Nat.cast_one,B] at Z
  refine ⟨b+d*i,?_⟩
  rw [eq_add_of_sub_eq Z,eq_add_of_sub_eq I,e]
  ring

theorem quarter_math (x y a b m n h T : R)
    (oa : Block.One a) (ob : Block.One b)
    (delta : 2*(x-y) ∣ a-b)
    (co : ∃ v, n=T*(h+(y-1)+4*v))
    (change : ∃ z, Block.One z ∧ m-n=T*(x-y)*z)
    (even : (2:R)∣h) (ox : Block.One x) (oy : Block.One y) :
    ∃ c, (1-x)*a*m-(1-y)*b*n = T*(x-y)*(2-x-y-h+4*c) := by
  obtain ⟨A,fa⟩ := oa
  obtain ⟨B,fb⟩ := ob
  obtain ⟨g,dg⟩ := delta
  obtain ⟨v,vn⟩ := co
  obtain ⟨z,⟨w,W⟩,Z⟩ := change
  have F : (1-x)*a*m-(1-y)*b*n =
      T*(x-y)*((1-x)*a*z + (2*(1-x)*g-b)*(h+(y-1)+4*v)) := by
    rw [eq_add_of_sub_eq Z,vn]
    linear_combination (1-x)*T*(h+(y-1)+4*v)*dg
  obtain ⟨h',hh⟩ := even
  obtain ⟨X,hx⟩ := ox
  obtain ⟨Y,hy⟩ := oy
  refine ⟨-X*(A+w+2*A*w) - (2*X*g+B)*(h'+Y+2*v)-v,?_⟩
  rw [F,eq_add_of_sub_eq fa,eq_add_of_sub_eq fb,eq_add_of_sub_eq W,
      eq_add_of_sub_eq hx,eq_add_of_sub_eq hy,hh]
  ring

theorem quarter_piece (p : 1≤t) (a : ℕ) (la : 2≤a) (ha : a<4) (ox : Odd x) (oy : Odd y) :
    ∃ c, piece (t+2) t a x-piece (t+2) t a y =
      2^(2*t)*((x:R)-y)*(2-x-y-phase t+4*c) := by
  have low := Nat.mul_le_mul_left (2^(t+1)) la
  have high := Nat.mul_lt_mul_of_pos_left ha (Nat.two_pow_pos (t+1))
  rw [←Nat.pow_succ] at low
  rw [show 4=(2:ℕ)^2 by rfl,←pow_add] at high
  obtain ⟨b,d,ob,od,D,X,Y⟩ := passed (by omega : 1≤t+2) low high x y
  rw [piece,piece,X,Y]
  exact quarter_math _ _ _ _ _ _ _ _ ob od D (coeff_at_odd p a oy)
    (wave_unit p a x y) (phase_even t) (Block.One.ofOdd ox) (Block.One.ofOdd oy)

end Window.High
