import FiveSaved
namespace Window.Block
open Finset

def FitsSlope (t x y : ℕ) := ∃ z : R, One z ∧
  sound t x-sound t y=(2:R)^(2*t-1)*((x:R)-y)*z

theorem both_sides {t : ℕ} (lo : 2≤t) (x : ℕ) :
    (2:R)^(2*t) ∣ sound t x := by
  have first : (2:R)^(2*t) ∣ sound t 1 := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero (t+1) two_ne)).mp
    rw [first_value,←pow_add]
    exact pow_dvd_pow _ (by have := room_first lo;omega)
  obtain ⟨y,par,base⟩ : ∃ y : ℕ, Even (x+y) ∧ (2:R)^(2*t) ∣ sound t y := by
    rcases Nat.even_or_odd x with a|a
    · exact ⟨2,a.add (by decide),dvd_trans (pow_dvd_pow _ (Nat.le_succ _))
        (two_control t (by omega))⟩
    · exact ⟨1,by rw [Nat.even_iff];have := Nat.odd_iff.mp a;omega,first⟩
  obtain ⟨z,_,e⟩ := calibrated _ (by omega : 0<t) _ _ par
  obtain ⟨r,h⟩ := par
  have d : (2:R) ∣ ((x:R)-y) := by
    refine ⟨(r:R)-y,?_⟩
    have a := congrArg (fun u : ℕ => (u:R)) h
    push_cast at a
    linear_combination a
  have v : (2:R)^(2*t) ∣ sound t x-sound t y := by
    rw [e]
    apply dvd_mul_of_dvd_left
    simpa only [←pow_succ,Nat.sub_add_cancel (show 1≤2*t by omega)] using
      (mul_dvd_mul (dvd_refl ((2:R)^(2*t-1))) d)
  simpa using dvd_add v base

theorem equal_parity {t x y : ℕ} (lo : 2≤t) : FitsSlope t x y ↔ Even (x+y) := by
  refine ⟨?_,calibrated t (by omega) x y⟩
  rintro ⟨z,unit,e⟩
  have v := dvd_sub (both_sides lo x) (both_sides lo y)
  rw [e,mul_assoc] at v
  have a : (2:R)∣(x:R)-y := by
    apply (unit.cancel 1 _).mp
    apply (mul_dvd_mul_iff_left (pow_ne_zero (2*t-1) two_ne)).mp
    rwa [←pow_add,Nat.sub_add_cancel (by omega : 1≤2*t)]
  have d : (2:R)^1 ∣ ((x+y:ℕ):R) := by
    rw [pow_one,Nat.cast_add,show (x:R)+y=(x-y)+2*y by ring]
    exact dvd_add a (dvd_mul_right _ _)
  rw [even_iff_two_dvd]
  exact (cast_dvd 1 _).mp d

theorem three_formula (x : ℕ) :
    (3:R)*sound 1 x=8*(x:R)^2-6*x+4 := by
  have h₁ := small_mul (4*x) 1 2 (dvd_mul_right _ _) (by decide) (by decide)
  have h₂ := small_mul (4*x) 2 2 (dvd_mul_right _ _) (by decide) (by decide)
  have h₃ := odd_inv 1
  have h₀ := odd_inv 0
  norm_num [O] at h₀ h₁ h₂ h₃
  have d : part (4*(x:R)) 2 = 2*x := mul_left_cancel₀ two_ne (by linear_combination h₂)
  norm_num [sound,highWave,wave,run,Finset.sum_range_succ,Finset.prod_range_succ,h₀,h₁,d]
  linear_combination (1-4*(x:R))*(1-2*x)*h₃

theorem three_slope (x y : ℕ) : FitsSlope 1 x y := by
  have inv : (3:R)*reciprocal 1=1 := by have h := odd_inv 1;norm_num [O] at h;exact h
  let a : R := 4*((x:R)+y)-3
  have odd : One a := ⟨2*((x:R)+y-1),by unfold a;ring⟩
  refine ⟨a*reciprocal 1,odd.mul (reciprocal_one _),?_⟩
  apply mul_left_cancel₀ (show (3:R)≠0 by norm_num)
  change 3*(sound 1 x-sound 1 y)=3*(2^1*((x:R)-y)*(a*reciprocal 1))
  unfold a
  linear_combination three_formula x - three_formula y -
    2*((x:R)-y)*(4*(x+y)-3)*inv

theorem exact_scope {t : ℕ} (pos : 0<t) (x y : ℕ) :
    FitsSlope t x y ↔ t=1 ∨ Even (x+y) := by
  by_cases h : t=1
  · subst t
    exact ⟨fun _ => .inl rfl,fun _ => three_slope x y⟩
  rw [or_iff_right h]
  exact equal_parity (by omega)

end Window.Block
