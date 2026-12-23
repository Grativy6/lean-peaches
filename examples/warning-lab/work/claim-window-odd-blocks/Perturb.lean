import BlockProduct

/- Split a block into its two halves. The left product multiplies
   the entire right half. Keeping both the size and variation of the
   error allows the normalization to survive repeated splitting. -/
noncomputable section
namespace Window.Block
open Finset

def wave (N t a : ℕ) : R :=
  ∑ j ∈ range (2^t), reciprocal (2^t*a+j) * run N (2^(t+1)*a) (2*j)

theorem wave_double (N t a : ℕ) :
    wave N (t+1) a = wave N t (2*a) +
      run N (2^(t+2)*a) (2^(t+1)) * wave N t (2*a+1) := by
  have e : 2^(t+1) = (2:ℕ)^t+2^t := by rw [Nat.pow_succ,Nat.mul_two]
  unfold wave
  conv => lhs; arg 1; arg 1; rw [e]
  rw [sum_range_add,mul_sum]
  congr 1
  · rw [←Nat.mul_assoc (2^t) 2 a,←Nat.mul_assoc (2^(t+1)) 2 a,←Nat.pow_succ,←Nat.pow_succ]
  · apply sum_congr rfl
    intro i _
    have x : 2*2^t = (2:ℕ)^(t+1) := Nat.pow_succ'.symm
    rw [Nat.mul_add 2 (2^t) i,x,run_split,
        show 2^t*(2*a+1) = 2^(t+1)*a+2^t by ring,
        show 2^(t+1)*(2*a+1) = 2^(t+2)*a+2^(t+1) by ring,
        ←Nat.add_assoc]
    ring

theorem harmonic_double (t a : ℕ) :
    harmonic (t+1) a = harmonic t (2*a) + harmonic t (2*a+1) := by
  have h (c i : ℕ) : part 0 (c+(i+1)) = 0 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : c+(i+1) ≠ 0) : ((c+(i+1):ℕ):R) ≠ 0)
    rw [part_mul (dvd_zero _),mul_zero]
  have eq (u r : ℕ) : wave 0 u r = harmonic u r := by simp [wave,harmonic,run,h]
  rw [←eq,←eq,←eq,wave_double]
  simp [run,h]

theorem perturbation (N u t : ℕ) (enough : 2^u ∣ N) (high : t+2 ≤ u) :
    ∃ f, Smooth f ∧ ∀ a, wave N t a = harmonic t a + (2:R)^(u+t-2) * f a := by
  induction t with
  | zero => exact ⟨fun _ => 0,Smooth.constant _,by simp [wave,harmonic,run]⟩
  | succ t ih =>
    obtain ⟨f,sm,err⟩ := ih (by omega)
    obtain ⟨g,ag,avg⟩ := sm.average
    obtain ⟨q,sq,eq⟩ := product_step N u (t+1) (2^(t+1)) enough (by omega) le_rfl
    obtain ⟨h,sh,_,eh⟩ := harmonic_normal t
    let z := fun j => h j + (2:R)^(u-t-2)*f j
    have sz : Smooth z := sh.add ((Smooth.constant _).mul sm)
    have right_eq (j : ℕ) : wave N t j = (2:R)^(2*t)*z j := by
      rw [err,eh]
      unfold z
      rw [mul_add,←mul_assoc _ _ (f j),←pow_add,show 2*t+(u-t-2)=u+t-2 by omega]
    refine ⟨fun a => g a + q a * z (2*a+1),ag.add (sq.mul (sz.down 1)),?_⟩
    intro a
    rw [wave_double,eq,harmonic_double,add_mul,one_mul,add_assoc,
      show wave N t (2*a+1) + (2:R)^(u-(t+1))*q a*wave N t (2*a+1) =
        wave N t (2*a+1) + 2^(u-(t+1))*q a*(2^(2*t)*z (2*a+1)) by rw [←right_eq]]
    rw [err,err]
    have e₁ : (2:R)^(u+(t+1)-2) = 2^(u+t-2)*2 := by
      rw [← pow_succ,show u+t-2+1=u+(t+1)-2 by omega]
    have e₂ : (2:R)^(u-(t+1))*2^(2*t) = 2^(u+(t+1)-2) := by
      rw [←pow_add,show u-(t+1)+2*t=u+(t+1)-2 by omega]
    rw [e₁] at e₂ ⊢
    linear_combination (2:R)^(u+t-2)*avg a + q a*z (2*a+1)*e₂

theorem normal_wave (N u t : ℕ) (enough : 2^u ∣ N) (high : t+3 ≤ u) (a : ℕ) :
    ∃ z : R, One z ∧ wave N t a = (2:R)^(2*t)*z := by
  obtain ⟨f,_,ef⟩ := perturbation N u t enough (by omega)
  obtain ⟨g,_,one,eg⟩ := harmonic_normal t
  have d : (2:R) ∣ 2^(u-t-2) := pow_dvd_pow _ (by omega : 1≤u-t-2)
  refine ⟨g a+2^(u-t-2)*f a,(one _).add (dvd_mul_of_dvd_left d _),?_⟩
  rw [ef,eg,mul_add,←mul_assoc _ _ (f a),←pow_add,show 2*t+(u-t-2)=u+t-2 by omega]

end Window.Block
