import Chunk
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {u t w r x y : ℕ}

/-- The first binary place where a normalized comparison responds. -/
def Reacts (u r x y e : ℕ) := ∃ z : R, Block.One z ∧
  level u r x - level u r y=2^e*((x:R)-y)*z

theorem even_pair (ox : Odd x) (oy : Odd y) : Even (x+y) := by
  rw [Nat.even_iff];have := Nat.odd_iff.mp ox;have := Nat.odd_iff.mp oy;omega

theorem first_piece (lo : 2≤u) (par : Even (x+y)) :
    Reacts u 0 x y (2*u-3) := by
  rw [Reacts,level_zero _ _ (by omega),level_zero _ _ (by omega),
    show 2*u-3=2*(u-1)-1 by omega]
  exact calibrated _ (by omega) x y par

theorem regular (hi : t+3≤u) (depth : HasDepth r t) (cap : 2*r≤2^u)
    (par : Even (x+y)) : Reacts u r x y (2*t) := by
  obtain ⟨w,ow,rfl⟩ := depth_form depth
  obtain ⟨a,oa,A⟩ := first_piece (by omega : 2≤u) par
  obtain ⟨b,ob,B⟩ := odd_tail hi ow cap x y
  have v : (2:R)∣2^(2*u-3-2*t) := pow_dvd_pow _ (by omega : 1≤2*u-3-2*t)
  refine ⟨_,ob.add (dvd_mul_of_dvd_left v a),?_⟩
  rw [show 2*u-3=2*t+(2*u-3-2*t) by omega,pow_add] at A
  linear_combination B + A

theorem from_two (lo : 2≤u) (cap : 2*r≤2^u) (pos : 0 < x) (poy : 0 < y)
    {e : ℕ} (change : Reacts u r x y e) :
    ∃ z : R, Block.One z ∧
      (y:R)*ways (row u x) (allowance u r) - (x:R)*ways (row u y) (allowance u r)=
      2^(u+e)*(x:R)*y*((x:R)-y)*z := by
  obtain ⟨a,oa,A⟩ := change
  refine ⟨a,oa,?_⟩
  rw [open_count (by omega) cap pos,open_count (by omega) cap poy,pow_add]
  linear_combination (2:R)^u*x*y*A


end Window.High
