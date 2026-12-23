import RouteLarge

namespace Stripes.Group3
open Seven

variable {x u t m : ℕ} {p : Route}

theorem short_reps (live : 0 < u) (tiny : u < t)
    (dv : (t:ℤ) ∣ (u:ℤ)-x ∨ (t:ℤ) ∣ (u:ℤ)+x) :
    u=x%t ∨ u=t-x%t := by
  have low : 0 < (u:ℤ) := by omega
  have short : (u:ℤ)<t := by omega
  rcases dv with minus|plus
  · have eq := (Int.modEq_iff_dvd.mpr minus).symm
    rw [Int.ModEq,Int.emod_eq_of_lt low.le short,← Int.natCast_emod] at eq
    exact Or.inl (by exact_mod_cast eq)
  rw [← sub_neg_eq_add] at plus
  have eq := (Int.modEq_iff_dvd.mpr plus).symm
  rw [Int.ModEq,Int.emod_eq_of_lt low.le short,Int.neg_emod,← Int.natCast_emod,
    Int.natAbs_natCast] at eq
  right
  split at eq <;> omega

theorem two_roots (late : 28 ≤ m) (small : m < 80) (ok : p.Valid)
    (live : 0 < u) (size : u*p.gap < p.w*length m)
    (low : (length m:ℤ) ∣ p.base u) :
    u=p.root%2^(m-4) ∨ u=2^(m-4)-p.root%2^(m-4) := by
  have eq : length m=2^(m-4)*2 := by
    rw [length,← pow_succ,show m-4+1=m-3 by omega]
  have short : u < 2^(m-4) := by
    by_contra! large
    have step := Nat.mul_le_mul_left u ok.shape.limit.le
    have same : p.w*length m = 2^(m-4)*(2*p.w) := by rw [eq];ring
    rw [same] at size
    exact size.not_ge ((Nat.mul_le_mul_right (2*p.w) large).trans step)
  have whole : (length m:ℤ) ∣ p.base p.root := by
    rw [length,Nat.cast_pow,Nat.cast_ofNat]
    exact dvd_trans (pow_dvd_pow _ (by omega : m-3 ≤ 76)) ok.short.root_ok
  have square : (2:ℤ)^(m-4+1) ∣ (u:ℤ)^2-(p.root:ℤ)^2 := by
    apply (cancel_odd ok.price.odd).mp
    have h := dvd_sub low whole
    rw [Route.base,Route.base,add_sub_add_left_eq_sub,← mul_sub,
      length,Nat.cast_pow,Nat.cast_ofNat] at h
    rwa [show m-4+1=m-3 by omega]
  have root : ¬(2:ℤ) ∣ (p.root:ℤ) := by
    exact_mod_cast (show ¬2 ∣ p.root by rw [← even_iff_two_dvd,Nat.not_even_iff_odd];exact ok.short.odd)
  have odd : ¬(2:ℤ) ∣ (u:ℤ) := by
    intro div
    have part := dvd_trans (show (2:ℤ) ∣ 2^(m-4+1) by
      simpa only [pow_one] using pow_dvd_pow (2:ℤ) (show 1 ≤ m-4+1 by omega)) square
    have unit := factor_odd root root
    rw [← sq] at unit
    apply unit
    have h := dvd_sub (dvd_pow div (by decide : 2≠0)) part
    simpa using h
  apply short_reps live short
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact (two_signs odd root).mp square

theorem short_impossible (late : 28 ≤ m) (small : m < 80) (ok : p.Valid)
    (live : 0 < u) (size : u*p.gap < p.w*length m)
    (hit : (length m:ℤ)^2*2^(p.precision m) ∣ p.amount (length m) u) : False := by
  have dyadic : (length m:ℤ)=2^(m-3) := by rw [length,Nat.cast_pow,Nat.cast_ofNat]
  have both := two_roots late small ok live size (square_low ok.price dyadic hit)
  have need := scale_zero ok.price dyadic hit
  have checks := ok.short.checks ⟨m-28,by omega⟩
  rw [show 28+(⟨m-28,by omega⟩ : Fin 52).val=m by dsimp;omega] at checks
  unfold Route.shortCheck at checks
  rcases both with eq|eq
  · have test := checks.1
    rw [← eq] at test
    exact (test.resolve_left size.not_ge) need
  have test := checks.2
  rw [← eq] at test
  exact (test.resolve_left size.not_ge) need

end Stripes.Group3
