import Stable
import Depth

namespace Window.Samples
open Window.K Window.Warning Window.Block

def reading (k m a r t : ℕ) := ways (r+stride m a*t) k

theorem depth_mul_odd (j x : ℕ) (odd : Odd x) : HasDepth (2^j*x) j := by
  refine ⟨dvd_mul_right _ _,fun d => ?_⟩
  rw [Nat.pow_succ] at d
  exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr
    (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) d))

theorem Stable.odd_jump {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (t j w : ℕ) (odd : Odd w) :
    HasDepth (reading k m a r (t+2^j*w)-reading k m a r t) (v+j) := by
  let y := reading k m a r (t+2^j*w)
  let x := reading k m a r t
  have ge : x ≤ y := ways_mono_runs _ _ _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)
  have same : y-x ≡ 2^(v+j)*w [MOD 2^(v+j+1)] := by
    apply Nat.ModEq.add_left_cancel' x
    rw [Nat.add_sub_of_le ge]
    exact h.rise hi t j w
  have d := depth_mul_odd (v+j) w odd
  exact ⟨(same.dvd_iff (Nat.pow_dvd_pow _ (Nat.le_succ _))).mpr d.1,
    fun dv => d.2 ((same.dvd_iff (dvd_refl _)).mp dv)⟩

theorem depth_at {j n : ℕ} (depth : HasDepth n j) (b : ℕ) :
    2^b ∣ n ↔ b ≤ j := by
  constructor
  · intro h
    by_contra! lt
    exact depth.2 (dvd_trans (Nat.pow_dvd_pow _ lt) h)
  · exact fun le => dvd_trans (Nat.pow_dvd_pow _ le) depth.1

theorem Stable.precision {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (x y b : ℕ) :
    reading k m a r x ≡ reading k m a r y [MOD 2^(v+b)] ↔ x ≡ y [MOD 2^b] := by
  have go (t z : ℕ) (lt : t < z) :
      reading k m a r t ≡ reading k m a r z [MOD 2^(v+b)] ↔ t ≡ z [MOD 2^b] := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lt.le
    obtain ⟨j,w,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : d ≠ 0)
    have ge : reading k m a r t ≤ reading k m a r z :=
      ways_mono_runs _ _ _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ lt.le) _)
    rw [Nat.modEq_iff_dvd' lt.le,Nat.modEq_iff_dvd' ge,hd,e,Nat.add_sub_cancel_left,
      depth_at (h.odd_jump hi t j w odd),depth_at (depth_mul_odd j w odd)]
    omega
  rcases lt_trichotomy x y with lt|eq|gt
  · exact go _ _ lt
  · subst y
    exact iff_of_true (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  · exact ⟨fun e => ((go _ _ gt).mp e.symm).symm,fun e => ((go _ _ gt).mpr e.symm).symm⟩

theorem Stable.public {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (x : ℕ) : reading k m a r x ≡ ways r k [MOD 2^v] := by
  have same : x ≡ 0 [MOD 2^0] := Nat.modEq_zero_iff_dvd.mpr (one_dvd _)
  have q := (h.precision hi x 0 0).mpr same
  simpa only [reading,Nat.mul_zero,Nat.add_zero] using q

end Window.Samples
