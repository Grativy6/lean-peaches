import FirstChange
namespace Window.Nineteen
open Window.Growing

noncomputable def corner (d : ℕ) := phase (spine d)
def Pass (d b : ℕ) := Attainable 16 (19^(d+2)) b

variable {d k b c x y : ℕ} {u v : ℤ}

theorem period_size (d : ℕ) : period d=342*19^d := by
  rw [period,pow_succ',←Nat.mul_assoc]

theorem positive (d : ℕ) : 0<period d := by unfold period;positivity

theorem phase_period (d : ℕ) :
    phase x ≡ phase y [MOD period d] ↔ x ≡ y [MOD 19^d] := by
  rw [period_size,phase,phase,Nat.ModEq.add_iff_left (Nat.ModEq.refl 5)]
  exact ⟨Nat.ModEq.mul_left_cancel' (by decide),fun h => h.mul_left' _⟩

theorem corner_lower (h : d≤k) : corner k ≡ corner d [MOD period d] :=
  (phase_period _).mpr (compatible h)

theorem corner_small (d : ℕ) : corner d<period d := by
  rw [period_size,corner,phase]
  have := (chosen d).1
  omega

theorem corner_mod (h : d≤k) : corner k%period d=corner d :=
  Eq.trans (corner_lower h) (Nat.mod_eq_of_lt (corner_small d))

theorem pass_corner (d : ℕ) : Pass d (corner d) :=
  (exponent_square d _).mpr ⟨0,by simp [Int.ModEq]⟩

theorem pass_same (h : c ≡ b [MOD period d]) : Pass d c ↔ Pass d b :=
  periodic_exponents ((period_exact d _ _).mpr h)

theorem pass_down (le : d≤k) (a : Pass k b) (same : c ≡ b [MOD period d]) : Pass d c := by
  obtain ⟨n,e⟩ := a
  exact (pass_same same).mpr ⟨n,e.of_dvd (pow_dvd_pow 19 (by omega : d+2≤k+2))⟩

theorem twice_dvd (x y d : ℕ) :
    (19:ℤ)^d∣2*((y:ℤ)-x) ↔ x ≡ y [MOD 19^d] := by
  rw [Nat.modEq_iff_dvd]
  push_cast
  refine ⟨fun h => ?_,fun h => dvd_mul_of_dvd_right h _⟩
  have e : 19^d∣2*((y:ℤ)-x).natAbs := by
    simpa only [Int.natAbs_mul,show (2:ℤ).natAbs=2 by decide] using
      (Int.natCast_dvd.mp (by push_cast;exact h : (↑(19^d:ℕ):ℤ)∣2*((y:ℤ)-x)))
  have odd : Nat.Coprime (19^d) 2 := (by decide : Nat.Coprime 19 2).pow_left _
  have a := Int.natCast_dvd.mpr (odd.dvd_of_dvd_mul_left e)
  push_cast at a
  exact a

theorem settled_square (le : d≤k) (openAt : ¬(19:ℤ)^d∣u) (eq : v ≡ u [ZMOD (19:ℤ)^d]) :
    square k v ↔ square d u := by
  have comparison : Initial k v u := by
    intro r _ dvd
    have lt : r<d := by
      by_contra! ge
      exact openAt (dvd_trans (pow_dvd_pow _ ge) dvd)
    exact eq.of_dvd (pow_dvd_pow _ lt)
  rw [first_only _ comparison]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z,h.of_dvd (pow_dvd_pow _ le)⟩
  · rintro ⟨z,h⟩
    have c : Initial k (z^2) u := by
      intro r _ dvd
      have lt : r<d := by
        by_contra! ge
        exact openAt (dvd_trans (pow_dvd_pow _ ge) dvd)
      exact h.of_dvd (pow_dvd_pow _ lt)
    exact (first_only k c).mp ⟨z,Int.ModEq.refl _⟩

theorem leaves (le : d≤k) (different : ¬ x ≡ spine d [MOD 19^d])
    (same : y ≡ x [MOD 19^d]) : Pass k (phase y) ↔ Pass d (phase x) := by
  unfold Pass
  rw [exponent_square,exponent_square]
  apply settled_square le
  · rw [twice_dvd]
    exact fun e => different e.symm
  have a := Int.natCast_modEq_iff.mpr same
  have f := Int.natCast_modEq_iff.mpr (compatible le)
  push_cast at a f
  exact (a.sub f).mul_left _

theorem settled (le : d≤k) (out : ¬b ≡ corner d [MOD period d])
    (eq : c ≡ b [MOD period d]) : Pass k c ↔ Pass d b := by
  refine ⟨fun h => pass_down le h eq.symm,?_⟩
  intro h
  have small := eq.of_dvd (show 342∣period d by rw [period_size];exact dvd_mul_right _ _)
  have base : c%18=b%18 := small.of_dvd (by decide)
  rcases (split d b).mp h with ok|special
  · exact (split k c).mpr (Or.inl (by rwa [base]))
  have eb := from_phase special.1
  have ec := from_phase (b:=c) (Eq.trans small special.1)
  have e : phase (c/342) ≡ phase (b/342) [MOD period d] := by rwa [ec,eb]
  have ne : ¬ b/342 ≡ spine d [MOD 19^d] := by
    rw [←phase_period,eb]
    exact out
  rw [←ec]
  exact (leaves le ne ((phase_period d).mp e)).mpr (by rwa [eb])

end Window.Nineteen
