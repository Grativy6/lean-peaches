import SignalShift
namespace Window.Nineteen
open Window.Fold Window.PrimeBand Window.Growing

variable {b d : ℕ}

theorem nine_times (d : ℕ) (w : ℤ) : square d (9*w) ↔ square d w := by
  constructor
  · rintro ⟨z,e⟩
    have h : Near 19 3 13 (fun x => 3*x) :=
      ⟨by decide,0,fun _ => 0,fun _ => Int.ModEq.refl _,by intro x;simp⟩
    let t := solve 13 (fun x => 3*x) z d
    have s : 3*t ≡ z [ZMOD (19:ℤ)^d] := h.solves _ _
    have m := (s.pow 2).trans e
    rw [show (3*t)^2=9*t^2 by ring,Int.modEq_iff_dvd,←mul_sub] at m
    exact ⟨t,Int.modEq_iff_dvd.mpr (strip_nine _ _ m)⟩
  · rintro ⟨z,h⟩
    exact ⟨3*z,by rw [show (3*z)^2=9*z^2 by ring];exact h.mul_left _⟩

theorem at_phase (d j : ℕ) :
    Pass d (phase j) ↔ square (d+2) (signal (phase j)) := by
  rw [Pass,special_iff (phase18 _),and_iff_right (phase342 _),square_at,
    first_only _ (signals d j),nine_times,
    square_drop _ _ (dvd_mul_of_dvd_left (by decide) _),
    and_iff_right (dvd_mul_right _ _),Int.mul_ediv_cancel_left _ (by decide)]

theorem zero_at_five : (361:ℤ)∣Q (scale*32) := by
  have p := pivot_zero 0
  have e : input (curve.pivot 0) ≡ scale*32 [ZMOD 361] := by
    rw [input,Int.modEq_iff_dvd]
    simp
  exact (stable_Q e).dvd_iff.mp p

theorem close_five (h : b%18=5) : left b ≡ scale*32 [ZMOD 19] := by
  have e := cycle b
  rwa [h,origin] at e

theorem low_factor (h : b%18=5) : (19:ℤ)∣signal b :=
  (stable_Q (close_five h)).dvd_iff.mpr (dvd_trans (by decide) zero_at_five)

theorem two_factors (h : b%18=5) : (361:ℤ)∣signal b ↔ b%342=5 := by
  have shift : signal b ≡ Q (scale*32)+8*(left b-scale*32) [ZMOD 361] :=
    Q_shift 1 (by decide) (Int.ModEq.refl _) (close_five h)
  rw [←coarse,shift.dvd_iff,Int.modEq_iff_dvd]
  have := zero_at_five
  omega

theorem full_special (h : b%18=5) (d : ℕ) :
    Pass d b ↔ square (d+2) (signal b) := by
  by_cases e : b%342=5
  · rw [←from_phase e]
    exact at_phase _ _
  rw [Pass,special_iff h,square_drop d _ (low_factor h),two_factors h]
  simp [e]

/-- At positive precision this is a complete test using only the exponent. -/
theorem every_depth (b d : ℕ) :
    Attainable 16 (19^(d+1)) b ↔
      b%18≠17 ∧ (b%18=5 → square (d+1) (signal b)) := by
  constructor
  · intro a
    refine ⟨always_missing (by omega) a,?_⟩
    intro h
    cases d with
    | zero => exact (single _).mpr (Or.inl (low_factor h))
    | succ d => exact (full_special h d).mp a
  · rintro ⟨ok,cond⟩
    by_cases e : b%18=5
    · cases d with
      | zero =>
        rw [pow_one]
        exact (rule19 _).mpr ok
      | succ d => exact (full_special e _).mpr (cond e)
    exact ordinary ok e _

end Window.Nineteen
