import LastBit

namespace LastBit
open Window.Settling Six

def apparent (d : Nat) := ∃ x : ℤ, 2^d∣(cleared 6).eval x ∧ 2^d∣Six.g x

private theorem mod_gap (x : ℤ) (h : 2^11∣x-362) :
    ¬2^12∣(cleared 6).eval x-Six.g x := by
  let P : ℤ → ℤ := fun y => 358+221*y+152*y^2-37*y^3+26*y^4-3*y^5
  have q : (2:ℤ)^11∣P x-P 362 := by
    let Q : Polynomial ℤ := 358+221*Polynomial.X+152*Polynomial.X^2-37*Polynomial.X^3+
      26*Polynomial.X^4-3*Polynomial.X^5
    have val (z : ℤ) : Q.eval z=P z := by simp [Q,P,Polynomial.eval_ofNat]
    rw [←val,←val]
    exact dvd_trans h (Polynomial.sub_dvd_eval_sub _ _ _)
  rw [Six.mod_two_exact,add_sub_cancel_left,pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)]
  intro u
  have bad : (2:ℤ)^11∣P 362 := (dvd_sub_right (show (2:ℤ)^11∣P x from u)).mp q
  exact (by decide : ¬(2:ℤ)^11∣P 362) bad

theorem candidate_price (d : Nat) : apparent d ↔ d≤11 := by
  have second : (2:ℤ)^12∣Six.g 362 := by decide +kernel
  constructor
  · rintro ⟨x,u,v⟩
    by_contra! high
    have dv : (2:ℤ)^12∣2^d := pow_dvd_pow 2 high
    have cut (y : ℤ) (e : 2^12∣Six.g y) : (2:ℤ)^11∣Six.half y := by
      rw [Six.integral,pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)] at e
      exact e
    have near := (Six.isometry x 362 11).mp (dvd_sub (cut x (dvd_trans dv v)) (cut 362 second))
    exact mod_gap x near (dvd_trans dv (dvd_sub u v))
  · intro ok
    have one : (2:ℤ)^11∣(cleared 6).eval 362 := by rw [family_eval];decide
    exact ⟨362,dvd_trans (pow_dvd_pow _ ok) one,dvd_trans (pow_dvd_pow _ (by omega : d≤12)) second⟩

end LastBit
