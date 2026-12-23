import CrossProduct
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

def piece (u t a x : ℕ) := run (2^u*x) 0 (2^(t+1)*a)*highWave u t x a

theorem add_block {u t w j : ℕ} (x : ℕ) (start : 2^t*j=2^(u-1)) :
    level u (2^t*w) x=level u 0 x+∑ i ∈ range w, piece u t (j+i) x := by
  induction w with
  | zero => simp
  | succ w ih =>
    have z := meter_step (2^u*x) t (j+w)
    rw [add_assoc j w, mul_add (2^t) j, mul_add (2^t) j] at z
    rw [start] at z
    simp only [level,add_zero] at ih ⊢
    rw [sum_range_succ,z,ih,add_assoc]
    rfl

theorem ordinary_piece {u t a : ℕ} (hi : t+3≤u)
    (lo : 2^u≤2^(t+1)*a) (lt : 2^(t+1)*a<2^(u+1)) (x y : ℕ) :
    ∃ z : R, Block.One z ∧ piece u t a x-piece u t a y=2^(2*t)*((x:R)-y)*z := by
  obtain ⟨b,c,_,oc,⟨h,dh⟩,X,Y⟩ := passed (by omega) lo lt x y
  obtain ⟨v,ov,V⟩ := normal_wave (2^u*y) u t (dvd_mul_right _ _) hi a
  obtain ⟨f,_,F⟩ := wave_response u t (by omega)
  obtain ⟨g,_,G⟩ := F x y (.inl (by omega))
  let m := (2:R)^(u-(t+3))*(f a+2*g a)
  have eq : highWave u t x a-highWave u t y a=2^(2*t)*((x:R)-y)*(2*m) := by
    rw [G,show u+t-2=2*t+(1+(u-(t+3))) by omega,pow_add,pow_add (2:R) 1]
    unfold m
    ring
  have w : highWave u t y a=2^(2*t)*v := V
  let r := (1-(x:R))*(b*m+h*v)
  refine ⟨-(c*v)+2*r,?_,?_⟩
  · obtain ⟨p,hp⟩ := oc.mul ov
    exact ⟨r-p-1,by linear_combination -hp⟩
  · rw [piece,piece,X,Y,eq_add_of_sub_eq eq,w]
    unfold r
    linear_combination (1-(x:R))*2^(2*t)*v*dh

theorem odd_tail {u t w : ℕ} (hi : t+3≤u) (od : Odd w)
    (cap : 2*(2^t*w)≤2^u) (x y : ℕ) :
    ∃ z : R, Block.One z ∧
      (level u (2^t*w) x-level u 0 x) - (level u (2^t*w) y-level u 0 y) =
      2^(2*t)*((x:R)-y)*z := by
  let j := 2^(u-1-t)
  have start : 2^t*j=2^(u-1) := by
    unfold j;rw [←pow_add,Nat.add_sub_of_le (by omega : t≤u-1)]
  have h : 2^(t+1)*j=(2:ℕ)^u := by
    rw [Nat.pow_succ',mul_assoc,start,←Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤u)]
  have f (i : ℕ) (l : i<w) := ordinary_piece hi
    (show 2^u≤2^(t+1)*(j+i) by rw [mul_add,h];omega)
    (by rw [mul_add,h,Nat.pow_succ 2 u,Nat.pow_succ',mul_assoc]
        have e := Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos (t+1))
        rw [Nat.pow_succ',mul_assoc,mul_assoc] at e
        omega) x y
  choose! Z odd eq using f
  refine ⟨_,odd_terms w od Z odd,?_⟩
  rw [add_block x start,add_block y start,add_sub_cancel_left,add_sub_cancel_left,
    ←sum_sub_distrib,Finset.mul_sum]
  exact sum_congr rfl fun i l => eq i (mem_range.mp l)

end Window.High
