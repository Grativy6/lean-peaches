import RouteData

namespace Stripes.Group3
open Seven

variable {p : Route} {l v j : ℤ} {n e : ℕ}

theorem factor_odd {a b : ℤ} (one : ¬2 ∣ a) (two : ¬2 ∣ b) : ¬2 ∣ a*b := by
  have h := (OrderTwo.unit one).mul (OrderTwo.unit two)
  simpa using h.upper

theorem scale_zero (ok : p.Bounds) (power : l=2^n)
    (hit : l^2*2^e ∣ p.amount l v) : l^2 ∣ p.pair l v := by
  have low := dvd_trans (dvd_mul_right (l^2) (2^e)) hit
  rw [Route.amount,dvd_add_left (dvd_mul_right (l^2) _)] at low
  rw [power,← pow_mul] at low ⊢
  exact (cancel_odd ok.norm).mp low

theorem square_low (ok : p.Bounds) (power : l=2^n)
    (hit : l^2*2^e ∣ p.amount l v) : l ∣ p.base v := by
  have init := dvd_trans (dvd_pow (dvd_refl l) (by decide : 2≠0)) (scale_zero ok power hit)
  rw [Route.pair,dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right l v) _)] at init
  exact init

theorem quotient_identity (ok : p.Bounds) (l v : ℤ) :
    p.a^2*p.amount l v =
      p.scale*(p.a+p.k*l*v)*p.c*p.total l v +
        l^2*(p.a^2*p.layer (v^2)-p.scale*p.D*p.k*v^2) := by
  have eq : p.c*p.total l v=p.a*p.base v+p.D*l*v := by
    unfold Route.total Route.base
    linear_combination v^2*ok.normA + l*v*ok.normB + ok.normC
  unfold Route.amount Route.pair Route.base
  unfold Route.base Route.D at eq
  unfold Route.D
  linear_combination -p.scale*(p.a+p.k*l*v)*eq

theorem forced (ok : p.Bounds) (power : l=2^n) (big : p.bits ≤ n)
    (pos : 0 < n) (hit : l^2*2^p.bits ∣ p.amount l v) :
    ∃ j, p.total l v=l^2*j ∧ j ≡ p.residue [ZMOD 2^p.bits] := by
  have div : (2:ℤ)^p.bits ∣ l := by rw [power]; exact pow_dvd_pow _ big
  have even : (2:ℤ) ∣ l := by rw [power];simpa using pow_dvd_pow (2:ℤ) pos
  have odd : ¬2 ∣ p.a+p.k*l*v := by
    rw [dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right even p.k) v)]
    exact ok.odd
  have a := dvd_mul_of_dvd_right hit (p.a^2)
  rw [quotient_identity ok] at a
  have base := dvd_trans (dvd_mul_right (l^2) ((2:ℤ)^p.bits)) a
  rw [dvd_add_left (dvd_mul_right (l^2) _)] at base
  have whole : l^2 ∣ p.total l v := by
    have unit := factor_odd (factor_odd ok.norm odd) ok.divisor
    rw [power,← pow_mul] at base ⊢
    rw [power] at unit
    exact (cancel_odd unit).mp base
  obtain ⟨j,form⟩ := whole
  refine ⟨j,form,?_⟩
  have nonzero : l≠0 := by rw [power];positivity
  rw [form,mul_left_comm _ (l^2),← mul_add,mul_dvd_mul_iff_left (by exact pow_ne_zero _ nonzero)] at a
  have sq : v^2 ≡ p.square [ZMOD 2^p.bits] := by
    have low := dvd_trans div (square_low ok power hit)
    rw [Int.modEq_iff_dvd]
    apply (cancel_odd ok.odd).mp
    convert dvd_sub ok.u2 low using 1
    unfold Route.base
    ring
  have empty := Int.modEq_zero_iff_dvd.mpr div
  have comp :
      p.scale*(p.a+p.k*l*v)*p.c*j+(p.a^2*p.layer (v^2)-p.scale*p.D*p.k*v^2) ≡
      p.scale*(p.a+p.k*0*v)*p.c*j+(p.a^2*p.layer p.square-p.scale*p.D*p.k*p.square)
        [ZMOD 2^p.bits] := by
    unfold Route.layer
    gcongr
  have test := comp.symm.trans (Int.modEq_zero_iff_dvd.mpr a)
  simp only [mul_zero,zero_mul,add_zero,← add_sub_assoc] at test
  have same := test.trans (Int.modEq_zero_iff_dvd.mpr ok.target).symm
  rw [Int.modEq_iff_dvd] at same ⊢
  apply (cancel_odd (factor_odd (factor_odd ok.norm ok.odd) ok.divisor)).mp
  convert same using 1
  ring

end Stripes.Group3
