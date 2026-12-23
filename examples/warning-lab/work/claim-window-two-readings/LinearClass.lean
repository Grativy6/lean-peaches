import TwoReadings

/- Solve A+D t ≡ 0 modulo M. The entire set of admissible t is empty
   or a single ordinary arithmetic progression. The stride is exact. -/
namespace Window.Samples

def spacing (M D : ℕ) := M / M.gcd D

def base (M A D : ℕ) : ℤ := -((A / M.gcd D : ℕ) : ℤ) * D.gcdA M

def phase (M A D : ℕ) : ℕ :=
  if M = M.gcd D then 0 else (base M A D).natMod (spacing M D)

theorem spacing_mul (M D : ℕ) : M.gcd D * spacing M D = M :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem spacing_pos (M D : ℕ) (pos : 0 < M) : 0 < spacing M D := by
  have h := spacing_mul M D
  by_contra! le
  rw [Nat.eq_zero_of_le_zero le,Nat.mul_zero] at h
  omega

theorem phase_small (M A D : ℕ) (pos : 0 < M) : phase M A D < spacing M D := by
  rw [phase]
  split
  · exact spacing_pos _ _ pos
  · exact Int.natMod_lt (Nat.ne_of_gt (spacing_pos _ _ pos))

theorem phase_eq (M A D : ℕ) (pos : 0 < M) :
    (phase M A D:ℤ) ≡ base M A D [ZMOD (spacing M D : ℤ)] := by
  rw [phase]
  split
  · rename_i e
    rw [spacing,←e,Nat.div_self pos,Nat.cast_one]
    simp [Int.ModEq]
  · have nz : (spacing M D : ℤ) ≠ 0 := by exact_mod_cast (spacing_pos _ _ pos).ne'
    rw [Int.natMod,Int.toNat_of_nonneg (Int.emod_nonneg _ nz)]
    exact Int.mod_modEq _ _

theorem phase_valid (M A D : ℕ) (pos : 0 < M) (ok : M.gcd D ∣ A) :
    M ∣ A+D*phase M A D := by
  have w := Nat.gcd_eq_gcd_ab D M
  rw [Nat.gcd_comm D M] at w
  have h : (A:ℤ) + (D:ℤ)*base M A D ≡ 0 [ZMOD (M:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have e : (A:ℤ) = ((A/M.gcd D:ℕ):ℤ)*(M.gcd D:ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel ok).symm
    refine ⟨-((A/M.gcd D:ℕ):ℤ)*D.gcdB M,?_⟩
    unfold base
    linear_combination -e - ((A/M.gcd D:ℕ):ℤ)*w
  have q := (phase_eq M A D pos).mul_left' (c:=(D:ℤ))
  have div : (M:ℤ) ∣ (D:ℤ)*(spacing M D:ℤ) := by
    have d := mul_dvd_mul_right (Nat.gcd_dvd_right M D) (spacing M D)
    rw [spacing_mul] at d
    exact_mod_cast d
  have e := ((q.of_dvd div).add_left A).trans h
  rw [←Nat.modEq_zero_iff_dvd,←Int.natCast_modEq_iff]
  push_cast
  exact e

theorem linear_iff (M A D t : ℕ) (pos : 0 < M) :
    M ∣ A+D*t ↔ M.gcd D ∣ A ∧ t % spacing M D = phase M A D := by
  constructor
  · intro h
    have d : M.gcd D ∣ A := (Nat.dvd_add_left
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right M D) t)).mp
      (dvd_trans (Nat.gcd_dvd_left _ _) h)
    have c := (Nat.modEq_zero_iff_dvd.mpr h).trans
      (Nat.modEq_zero_iff_dvd.mpr (phase_valid _ _ _ pos d)).symm
    have e := (Nat.ModEq.add_left_cancel' A c).cancel_left_div_gcd pos
    exact ⟨d,Eq.trans e (Nat.mod_eq_of_lt (phase_small _ _ _ pos))⟩
  · rintro ⟨ok,eq⟩
    have e : t ≡ phase M A D [MOD spacing M D] := by
      change _ % _ = _ % _
      rwa [Nat.mod_eq_of_lt (phase_small _ _ _ pos)]
    have q := e.mul_left' (c:=D)
    have d := mul_dvd_mul_right (Nat.gcd_dvd_right M D) (spacing M D)
    rw [spacing_mul] at d
    exact Nat.modEq_zero_iff_dvd.mp
      (((q.of_dvd d).add_left A).trans (Nat.modEq_zero_iff_dvd.mpr (phase_valid _ _ _ pos ok)))

theorem spacing_pow (b D : ℕ) :
    spacing (2^b) D = 2^(spacing (2^b) D).log2 := by
  obtain ⟨e,_,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show spacing (2^b) D ∣ 2^b from Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  rw [h,Nat.log2_two_pow]

end Window.Samples
