import OddFrontier
noncomputable section
namespace Window.Block
open Finset

/-- Compare two choices of the high part of N while keeping the same
    address. A common linear response survives after one more division. -/
def RowProduct (u t r x a : ℕ) :=
  run (2^u*x) (2^(t+1)*a) r

theorem factor_read {u t r : ℕ} (high : t≤u) (q : ℕ → R)
    (eq : ∀ a, ((2^(t+1)*a+(r+1):ℕ):R)*q a=(2:R)^t) (x a : ℕ) :
    part ((2^u*x:ℕ):R) (2^(t+1)*a+(r+1)) = (2:R)^(u-t) * (x:R) * q a := by
  let j := 2^(t+1)*a+(r+1)
  have e : (j:R)*((2:R)^(u-t) * (x:R) * q a) = ((2^u*x:ℕ):R) := by
    rw [mul_left_comm,show (j:R)*q a=(2:R)^t from eq a,Nat.cast_mul,
        Nat.cast_pow,Nat.cast_ofNat,mul_right_comm,←pow_add,Nat.sub_add_cancel high]
  apply mul_left_cancel₀ (show (j:R)≠0 from Nat.cast_ne_zero.mpr (by unfold j;omega))
  rw [part_mul (show (j:R)∣((2^u*x:ℕ):R) from ⟨_,e.symm⟩),e]

theorem row_extend (u t r x a : ℕ) :
    RowProduct u t (r+1) x a=RowProduct u t r x a*
      (1-part ((2^u*x:ℕ):R) (2^(t+1)*a+(r+1))) := by
  rw [RowProduct,run,prod_range_succ]
  rfl

theorem product_response (u t r : ℕ) (high : t+1≤u) (len : r≤2^t) :
    ∃ f, Smooth f ∧ ∀ x y : ℕ, ∃ g, Smooth g ∧ ∀ a,
      RowProduct u t r x a - RowProduct u t r y a =
        (2:R)^(u-t)*((x:R)-y)*(f a+2*g a) := by
  induction r with
  | zero =>
    exact ⟨fun _ => 0,Smooth.constant _,fun x y =>
      ⟨fun _ => 0,Smooth.constant _,by simp [RowProduct,run]⟩⟩
  | succ r ih =>
    obtain ⟨f,sf,e⟩ := ih (by omega)
    obtain ⟨q,sq,m⟩ := slope_part t r len
    have step := factor_read (u:=u) (by omega : t≤u) q m
    refine ⟨fun a => f a-q a,sf.sub sq,?_⟩
    intro x y
    obtain ⟨g,sg,v⟩ := e x y
    obtain ⟨h,sh,old⟩ := product_step (2^u*y) u t r (dvd_mul_right _ _) (by omega) (by omega)
    let B := (2:R)^(u-t-1)
    have b : (2:R)^(u-t)=2*B := by unfold B;rw [←pow_succ',Nat.sub_add_cancel (by omega)]
    let z := fun a => g a-B*q a*((x:R)*(f a+2*g a)+h a)
    have smooth : Smooth z := sg.sub (((Smooth.constant _).mul sq).mul
      (((Smooth.constant _).mul (sf.add ((Smooth.constant _).mul sg))).add sh))
    refine ⟨z,smooth,?_⟩
    intro a
    have a0 : RowProduct u t r y a=1+(2:R)^(u-t)*h a := old a
    have a1 := eq_add_of_sub_eq (v a)
    rw [row_extend,row_extend,step,step,a1,a0,b]
    unfold z
    ring

end Window.Block
