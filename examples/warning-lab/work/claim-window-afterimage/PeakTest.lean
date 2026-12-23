import PeakShape
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {a b c d h m n u v x : ℕ}

theorem Peak.all_rows (p : Peak u v c h) (x b : ℕ) :
    2^b∣val u v x ↔ b≤h ∧ x≡c [MOD 2^half b] := by
  have more : c≤x+2^b*c :=
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b)).trans (Nat.le_add_left _ _)
  obtain ⟨y,eq⟩ := Nat.exists_eq_add_of_le more
  have move : c+y≡x [MOD 2^b] := by
    rw [←eq]; exact Nat.add_mul_mod_self_left _ _ _
  have small := move.of_dvd (Nat.pow_dvd_pow 2 (show half b≤b by unfold half;omega))
  have step : val u v (c+y)≡val u v x [MOD 2^b] :=
    ((move.pow 2).add (move.mul_left u)).add_right _
  rw [←step.dvd_iff (dvd_refl _), p.right]
  apply and_congr_right
  intro _
  have t : c≡c+y [MOD 2^half b] ↔ 2^half b∣y := by
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rw [←t]
  exact ⟨fun e => (e.trans small).symm,fun e => (small.trans e).symm⟩

theorem power_exact (t : ℕ) : HasDepth (2^t) t :=
  ⟨dvd_refl _, fun bad => (Nat.not_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2)
    (Nat.lt_succ_self t))) (Nat.le_of_dvd (Nat.two_pow_pos _) bad)⟩

theorem peak_iff (f : HasDepth (val u v c) h) :
    Peak u v c h ↔ ∀ x, ¬2^(h+1)∣val u v x := by
  constructor
  · intro p x g
    exact Nat.not_succ_le_self _ ((p.all_rows x _).mp g).1
  intro all
  refine ⟨f,?_,?_⟩
  · by_contra bad
    have z : 0<2*c+u := by
      by_contra! q;exact bad ((Nat.eq_zero_of_le_zero q).symm ▸ dvd_zero _)
    obtain ⟨t,T⟩ := depth_exists _ z
    have lt : t<half h := by
      by_contra! ge;exact bad (dvd_trans (Nat.pow_dvd_pow _ ge) T.1)
    have r := times_depth (power_exact (h-t))
      (plus_deep T (Nat.pow_dvd_pow 2 (show t+1≤h-t by unfold half at lt;omega)))
    rw [Nat.sub_add_cancel (by unfold half at lt;omega : t≤h),add_comm (2*c+u)] at r
    apply all (c+2^(h-t));rw [plus];exact twice_exact f r
  intro even deep
  have r := times_depth (power_exact (half h)) (plus_deep (power_exact (half h)) deep)
  rw [show half h+half h=h by unfold half;omega] at r
  apply all (c+2^(half h));rw [plus];exact twice_exact f r

end Window.Spill
