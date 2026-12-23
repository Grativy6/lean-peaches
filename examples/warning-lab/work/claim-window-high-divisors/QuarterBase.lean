import Resolution
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {t : ℕ}

-- At exactly one height the small block gives a two instead of a zero modulo four.
def phase (t : ℕ) : R := if t=1 then 2 else 0

theorem start_four (p : 1≤t) :
    ∃ b : R, sound t 2 = 2^(2*t)*(phase t+4*b) := by
  rcases Nat.eq_or_lt_of_le p with eq|lt
  · subst t
    have f := three_formula 2
    refine ⟨0,?_⟩
    norm_num [phase] at f ⊢
    apply mul_left_cancel₀ (show (3:R)≠0 by norm_num)
    linear_combination f
  have h := record t (by decide : 0<2)
  rw [position_eq,(odd_half (limit t)).1,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,←pow_succ] at h
  have v : (2:R)^(2*t+2)∣sound t 2 := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero (t+1+1) two_ne)).mp
    rw [←h,←pow_add]
    apply pow_dvd_pow
    have := room_first lt
    omega
  obtain ⟨b,e⟩ := v
  refine ⟨b,?_⟩
  rw [e,pow_add,phase,ite_eq_right (by omega : t≠1)]
  ring

theorem smooth_start (t : ℕ) :
    ∃ f, Smooth f ∧ ∀ a, highWave (t+2) t 1 a = 2^(2*t)*f a := by
  obtain ⟨z,sz,Z⟩ := perturbation (2^(t+2)*1) (t+2) t (dvd_mul_right _ _) le_rfl
  obtain ⟨h,sh,_,H⟩ := harmonic_normal t
  refine ⟨_,sh.add sz,?_⟩
  intro a
  rw [highWave,Z,H,show t+2+t-2=2*t by omega,mul_add]

theorem two_places {a b c : R} (ev : (2:R)∣a)
    (o : Block.One c) (join : (4:R)∣a+c*b) : (4:R)∣b-a := by
  obtain ⟨d,D⟩ := ev
  obtain ⟨j,J⟩ := join
  obtain ⟨i,I⟩ := o
  have bv : b=2*(2*j-d-i*b) := by linear_combination J-D-b*I
  refine ⟨j-d-i*(2*j-d-i*b),?_⟩
  linear_combination J - 2*D - b*I - 2*i*bv

theorem first_values (p : 1≤t) (a : ℕ) :
    ∃ b : R, highWave (t+2) t 1 a = 2^(2*t)*(phase t+4*b) := by
  obtain ⟨f,hf,F⟩ := smooth_start t
  obtain ⟨b,h⟩ := start_four p
  have eq : f 0=phase t+4*b := by
    apply mul_left_cancel₀ (pow_ne_zero (2*t) two_ne)
    rw [←F,←h,sound,highWave,highWave,mul_one,Nat.pow_succ 2 (t+1)]
  have div : (2:R)∣f 0 := by
    rw [eq,phase]
    split
    · exact ⟨1+2*b,by ring⟩
    · exact ⟨2*b,by ring⟩
  let c := RowProduct (t+2) (t+1) (2^(t+1)) 1 0
  have oc : Block.One c := by
    unfold c RowProduct
    rw [mul_zero]
    exact run_one _ (t+2) _ (dvd_mul_right _ _)
      (Nat.pow_lt_pow_right (by decide) (by omega))
  have scale : (4:R) ∣ f 0+c*f 1 := by
    have v := both_sides (show 2≤t+1 by omega) 1
    rw [sound,more_wave,mul_zero,zero_add,F,F] at v
    apply (mul_dvd_mul_iff_left (pow_ne_zero (2*t) two_ne)).mp
    rw [mul_add,mul_left_comm _ c,show (2:R)^(2*t)*4=2^(2*(t+1)) by
      rw [show 2*(t+1)=2*t+2 by omega,pow_add];ring]
    exact v
  have shift := two_places div oc scale
  have all : (4:R) ∣ f a-f 0 := by
    rcases Nat.even_or_odd' a with ⟨j,e|e⟩
    · subst a
      obtain ⟨v,E⟩ := hf (2*j) 0
      push_cast at E
      exact ⟨j*v,by linear_combination E⟩
    · subst a
      obtain ⟨v,E⟩ := hf (2*j+1) 1
      push_cast at E
      have g : (4:R)∣f (2*j+1)-f 1 := ⟨j*v,by linear_combination E⟩
      simpa using dvd_add g shift
  obtain ⟨r,z⟩ := all
  refine ⟨b+r,?_⟩
  rw [F,eq_add_of_sub_eq z,eq];ring

end Window.High
