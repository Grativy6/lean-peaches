import ShiftTarget

namespace Window.Nineteen
open Window.Fold

theorem forward {x y r : ℕ} (le : x≤y) (close : x ≡ y [MOD 19^r]) :
    view (phase y)-view (phase x) ≡ 7*((y:ℤ)-x) [ZMOD (19:ℤ)^(r+1)] := by
  obtain ⟨k,t⟩ := (Nat.modEq_iff_dvd' le).mp close
  have eq : y=x+19^r*k := by omega
  rw [eq]
  push_cast
  rw [add_sub_cancel_left,←mul_assoc]
  simpa only [add_sub_cancel_left] using (first_new_digit r x k).sub_right (view (phase x))

theorem target_motion {x y r : ℕ} (close : x ≡ y [MOD 19^r]) :
    view (phase y)-view (phase x) ≡ 7*((y:ℤ)-x) [ZMOD (19:ℤ)^(r+1)] := by
  rcases le_total x y with low|low
  · exact forward low close
  · convert (forward low close.symm).neg using 1 <;> ring

theorem adjacent_digit {x y d r : ℕ} (low : r<d) (close : x ≡ y [MOD 19^r]) :
    (addr d y:ℤ)-addr d x ≡ 2*((y:ℤ)-x) [ZMOD (19:ℤ)^(r+1)] := by
  have step := target_motion close
  have delta := ((address_rule d y).sub (address_rule d x)).of_dvd
    (pow_dvd_pow (19:ℤ) low)
  have h : (13:ℤ)*((addr d y:ℤ)-addr d x) ≡ 7*((y:ℤ)-x) [ZMOD (19:ℤ)^(r+1)] := by
    simpa only [line,add_sub_add_left_eq_sub,←mul_sub] using delta.trans step
  have diff : (19:ℤ)^r ∣ (y:ℤ)-x := by
    have h := Nat.modEq_iff_dvd.mp close
    push_cast at h
    exact h
  have lift : 7*((y:ℤ)-x) ≡ 13*(2*((y:ℤ)-x)) [ZMOD (19:ℤ)^(r+1)] := by
    rw [Int.modEq_iff_dvd,pow_succ',show 13*(2*((y:ℤ)-x))-7*((y:ℤ)-x)=19*((y:ℤ)-x) by ring]
    exact mul_dvd_mul (dvd_refl _) diff
  exact ((line_ok d).exact _).mp ((h.trans lift).add_left (curve.base d))

theorem narrow_center (d : ℕ) : ∃! j, j<19^d ∧ addr d j=0 := by
  obtain ⟨j,l,h⟩ := all_addresses (by positivity : 0<19^d)
  exact ⟨j,⟨l,h⟩,fun i a => no_repeats a.1 l (a.2.trans h.symm)⟩

noncomputable def spine (d : ℕ) : ℕ := Classical.choose (narrow_center d).exists

theorem chosen (d : ℕ) : spine d<19^d ∧ addr d (spine d)=0 :=
  Classical.choose_spec (narrow_center d).exists

theorem at_spine (d : ℕ) :
    curve.base d ≡ view (phase (spine d)) [ZMOD (19:ℤ)^d] := by
  have t := address_rule d (spine d)
  simpa only [line,(chosen d).2,Nat.cast_zero,mul_zero,add_zero] using t

theorem compatible {d k : ℕ} (le : d≤k) :
    spine k ≡ spine d [MOD 19^d] := by
  have start := (at_spine k).symm.of_dvd (pow_dvd_pow _ le)
  exact (view_exact d _ _).mp ((start.trans (curve.stable (curve.consistent le))).trans (at_spine d))

end Window.Nineteen
