import EvenTails
import SevenWord

namespace Stripes.Left
open Seven

variable {f a g b c l u V H : ℤ} {tail : ℤ → ℤ → ℤ}

def mixed (f a g b : ℤ) := a*g-f*b

theorem isolate (eq : c*V=a*(f+a*u^2)+mixed f a g b*l*u) :
    a^2*price f a g b tail l u =
    21*(a+b*l*u)*c*V+l^2*(a^2*tail l u-21*mixed f a g b*b*u^2) := by
  unfold price mixed
  unfold mixed at eq
  linear_combination -21*(a+b*l*u)*eq

theorem carry (positive : 0 < l) (dyadic : ∃ n : ℕ, l=2^n)
    (div : 65536 ∣ l) (odd : ¬2 ∣ 21*(a+b*l*u)*c)
    (eq : c*V=a*(f+a*u^2)+mixed f a g b*l*u)
    (hit : l^2*65536 ∣ price f a g b tail l u) :
    65536 ∣ f+a*u^2 ∧
    ∃ j : ℤ, V=l^2*j ∧ 65536 ∣ 21*a*c*j+a^2*tail l u-21*mixed f a g b*b*u^2 := by
  have low : 65536 ∣ f+a*u^2 := by
    have base := dvd_trans (dvd_mul_left 65536 (l^2)) hit
    rw [price] at base
    have old : 65536 ∣ l^2*tail l u :=
      dvd_mul_of_dvd_left (dvd_pow div (by decide : 2≠0)) _
    have new : 65536 ∣ 21*(l*u*(g+b*u^2)) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div _) _) _
    rw [dvd_add_left old,mul_add,dvd_add_left new] at base
    exact (cancel_odd (d:=16) (by decide : ¬(2:ℤ) ∣ 21)).mp base
  have both := dvd_mul_of_dvd_right hit (a^2)
  rw [isolate eq] at both
  have coarse := dvd_trans (dvd_mul_right (l^2) 65536) both
  rw [dvd_add_left (dvd_mul_right (l^2) _)] at coarse
  have whole : l^2 ∣ V := by
    obtain ⟨n,hl⟩ := dyadic
    rw [hl,← pow_mul] at coarse ⊢
    rw [hl] at odd
    exact (cancel_odd odd).mp coarse
  obtain ⟨j,form⟩ := whole
  refine ⟨low,j,form,?_⟩
  rw [form,mul_left_comm _ (l^2),← mul_add,
    mul_dvd_mul_iff_left (by positivity : l^2≠0)] at both
  have drop : 65536 ∣ l*(21*b*u*c*j) := dvd_mul_of_dvd_left div _
  convert dvd_sub both drop using 1
  ring

theorem reduce_price {w x y j : ℤ}
    (square : u^2 ≡ w [ZMOD 65536]) (last : tail l u ≡ x [ZMOD 65536])
    (odd : ¬2 ∣ 21*a*c)
    (step : 65536 ∣ 21*a*c*j+a^2*tail l u-21*mixed f a g b*b*u^2)
    (value : 21*a*c*y+a^2*x-21*mixed f a g b*b*w ≡ 0 [ZMOD 65536]) :
    j ≡ y [ZMOD 65536] := by
  have first : 21*a*c*j+a^2*tail l u-21*mixed f a g b*b*u^2 ≡
      21*a*c*j+a^2*x-21*mixed f a g b*b*w [ZMOD 65536] := by gcongr
  have same := (first.symm.trans (Int.modEq_zero_iff_dvd.mpr step)).trans value.symm
  rw [Int.modEq_iff_dvd] at same ⊢
  apply (cancel_odd (d:=16) odd).mp
  convert same using 1 <;> ring

theorem low_square {w : ℤ} (odd : ¬2 ∣ a) (low : 65536 ∣ f+a*u^2)
    (eq : 65536 ∣ f+a*w) : u^2 ≡ w [ZMOD 65536] := by
  apply Int.modEq_iff_dvd.mpr
  apply (cancel_odd (d:=16) odd).mp
  convert dvd_sub eq low using 1 <;> ring

end Stripes.Left
