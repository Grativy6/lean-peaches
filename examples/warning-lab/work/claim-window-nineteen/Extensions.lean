import Corner19

namespace Window.Nineteen

noncomputable def next (d : ℕ) := spine (d+1)/19^d
noncomputable def child (d i : ℕ) := corner d + period d*i

def accepts (even : Bool) (a i : ℕ) : Prop :=
  i=a ∨ (even=true ∧ digit (2*((i:ℤ)-a)) ∈ bright)

instance (e : Bool) (a i : ℕ) : Decidable (accepts e a i) := by
  unfold accepts
  infer_instance

theorem last_digit (d : ℕ) (z : ℤ) :
    square (d+1) (19^d*z) ↔ 19∣z ∨ (d%2=0 ∧ digit z∈bright) := by
  induction d using Nat.twoStepInduction with
  | zero => simpa using single z
  | one =>
    have h : (361:ℤ)∣19*z ↔ 19∣z := by omega
    rw [pow_one,square_drop 0 _ (dvd_mul_right _ _),h]
    simp [all_zero]
  | more d ih _ =>
    have e : (19:ℤ)^(d+2)*z=361*(19^d*z) := by ring
    rw [e,show d+2+1=d+1+2 by omega,square_drop _ _ (dvd_mul_of_dvd_left (by decide) _),
        and_iff_right (dvd_mul_right _ _),Int.mul_ediv_cancel_left _ (by decide),
        show (d+2)%2=d%2 by omega]
    exact ih

theorem next_small (d : ℕ) : next d<19 := by
  rw [next,Nat.div_lt_iff_lt_mul (by positivity),←pow_succ']
  exact (chosen _).1

theorem next_place (d : ℕ) :
    spine (d+1)=spine d+19^d*next d := by
  have e : spine (d+1)%19^d=spine d :=
    Eq.trans (compatible (Nat.le_succ d)) (Nat.mod_eq_of_lt (chosen d).1)
  rw [←e,next,Nat.mod_add_div]

theorem phase_step (d i : ℕ) : child d i = phase (spine d+19^d*i) := by
  rw [child,corner,period_size,phase,phase]
  ring

theorem next_corner (d : ℕ) : corner (d+1)=child d (next d) := by
  rw [phase_step,←next_place,corner]

theorem one_step (d i : ℕ) (bound : i<19) :
    Pass (d+1) (child d i) ↔ accepts (decide (d%2=0)) (next d) i := by
  rw [Pass,phase_step,exponent_square,next_place]
  push_cast
  have eq : 2*(((spine d:ℤ)+19^d*i)-((spine d:ℤ)+19^d*next d))=
      19^d*(2*((i:ℤ)-next d)) := by ring
  have lt := next_small d
  rw [eq,last_digit,accepts,decide_eq_true_eq]
  exact or_congr (by omega) Iff.rfl

theorem options_table (e : Bool) {a : ℕ} (h : a<19) :
    ((Finset.range 19).filter (accepts e a)).card = if e then 10 else 1 := by
  have tab : ∀ z : Bool, ∀ j : Fin 19,
      ((Finset.range 19).filter (accepts z j.val)).card =
      if z then 10 else 1 := by decide +kernel
  exact tab e ⟨a,h⟩

theorem children (d : ℕ) :
    tally 19 (fun i => Pass (d+1) (child d i))=if d%2=0 then 10 else 1 := by
  let p := accepts (decide (d%2=0)) (next d)
  have eq : group 19 (fun i => Pass (d+1) (child d i))=(Finset.range 19).filter p := by
    ext i
    rw [item,Finset.mem_filter,Finset.mem_range]
    exact and_congr_right (one_step d i)
  rw [tally,eq]
  have r := options_table (decide (d%2=0)) (next_small d)
  simpa only [p,decide_eq_true_eq] using r

end Window.Nineteen
