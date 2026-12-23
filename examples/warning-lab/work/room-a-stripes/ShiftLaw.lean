import ShiftTerms

noncomputable section
namespace Stripes.Slide
open Center Moments Finset Polynomial Window.Settling

variable {b a k t m J r e y j h p H R : ℕ}

def factor (b : ℕ) := C ((-1:ℤ)^b)*base b

theorem pad_sum (le : b ≤ J) : shortMoment b a J=shortMoment b a b := by
  symm
  refine sum_subset (range_mono (by omega : b+1 ≤ J+1)) ?_
  intro i _ out
  rw [mem_range_succ_iff] at out
  simp [Stripes.w,Nat.choose_eq_zero_of_lt (by omega : b < i)]

theorem base_eq (le : b ≤ J) (above : b < a) :
    (((factor b).eval (a:ℤ):ℤ):ℚ)*shortMoment b a J =
      (((cleared b).eval (a:ℤ):ℤ):ℚ) := by
  rw [pad_sum le,factor,eval_mul,eval_C,Int.cast_mul,mul_assoc,
    mul_comm _ (shortMoment _ _ _),shortMoment,Center.scaled b b a above,
    Moments.clears,eval_mul,eval_C,Int.cast_mul,← mul_assoc,← sq,← Int.cast_pow]
  have sign : ((-1:ℤ)^b)^2=1 := by rw [← pow_mul,mul_comm,pow_mul];simp
  rw [sign,Int.cast_one,one_mul]

theorem base_law (le : b ≤ J) (g : Reading b m R J H a t) :
    High ((((cleared b).eval (a:ℤ):ℤ):ℚ)+
      (((factor b).eval (a:ℤ):ℤ):ℚ)*shift b m t a J) H := by
  rw [← base_eq le (le.trans_lt g.above),← mul_add]
  apply mul_int
  have eq : shortMoment b a J+shift b m t a J=shortMoment (row b m t) a J := by
    rw [shortMoment,shift,shortMoment,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← add_div,increase,add_sub_cancel]
  rw [eq]
  exact g.hit

theorem old_root (le : b ≤ J) (g : Reading b m R J H a t)
    (safe : Clear a J e) (first : p ≤ H) (second : p+e ≤ m) :
    old b p a := by
  have cost := mul_int (shift_cost safe b m t) ((factor b).eval (a:ℤ))
  have value := ((base_law le g).of_le (by omega : (p:ℤ) ≤ H)).sub
    (cost.of_le (by omega))
  rw [add_sub_cancel_right,high_int] at value
  exact value

theorem at_fixed_base (b t : ℕ) (safe : Clear a J e) (next : Clear y J e)
    (near : (2:ℤ)^r ∣ (a:ℤ)-y) (le : r ≤ m) :
    High ((((factor b).eval (a:ℤ):ℤ):ℚ)*shift b m t a J-
      t*((((factor b).eval (y:ℤ):ℤ):ℚ)*shift b m 1 y J)) ((m:ℤ)+r-2*e) := by
  have low := high_int.mpr (dvd_trans near (sub_dvd_eval_sub _ _ (factor b)))
  rw [Int.cast_sub] at low
  have cost := low.mul (shift_cost safe b m t)
  have change := mul_int (shift_linear b t safe next near le) ((factor b).eval (y:ℤ))
  convert change.add (cost.of_le (by omega)) using 1
  ring

def velocity (b m y J : ℕ) :=
  (((factor b).eval (y:ℤ):ℤ):ℚ)*shift b m 1 y J

theorem tangent (le : b ≤ J) (g : Reading b m R J H a t)
    (safe : Clear a J e) (next : Clear y J e)
    (near : (2:ℤ)^r ∣ (a:ℤ)-y) (enough : r ≤ m)
    (precise : h ≤ H) (room : h+2*e ≤ 2*r) :
    High ((((cleared b).eval (y:ℤ):ℤ):ℚ)+
      (((cleared b).derivative.eval (y:ℤ):ℤ):ℚ)*((a:ℚ)-y)+t*velocity b m y J) h := by
  have rem := dvd_trans (by rw [sq,show 2*r=r+r by omega,pow_add]
                            exact mul_dvd_mul near near :
      (2:ℤ)^(2*r) ∣ ((a:ℤ)-y)^2) (Window.Settling.remainder (cleared b) y a)
  have price := high_int.mpr rem
  rw [Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at price
  have change := at_fixed_base b t safe next near enough
  have start := (base_law le g).of_le (by omega : (h:ℤ) ≤ H)
  convert (start.sub (change.of_le (by omega))).sub (price.of_le (by omega)) using 1
  unfold velocity
  ring

end Stripes.Slide
