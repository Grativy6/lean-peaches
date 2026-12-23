import PowersOnly
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {k a w m : ℕ}

theorem wide_tests (m w : ℕ) {i : ℕ} (hi : i∈wideRows m) :
    2^(rent (wideRows m) i+radius (wideRows m) i-w)∣ways i (2^m) := by
  have h := wide_cost hi
  apply dvd_trans (Nat.pow_dvd_pow _ (by omega : rent (wideRows m) i+radius (wideRows m) i-w≤2^m*m))
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have e := Lift.rebuild_spec m (2^m*m) (Lift.rebuild m (2^m*m) j 0) 0
  rw [rebuild_low _ _ _ (mem_range.mp hj)] at e
  apply Nat.modEq_zero_iff_dvd.mp
  apply e.mpr
  rw [Nat.mod_eq_of_lt]
  have small := Lift.inverse_range m (2^m) j 0 (2^m*m)
  have bound := Nat.mul_le_mul_left (2^m) small
  rw [Nat.mul_succ] at bound
  unfold Lift.rebuild
  rw [pow_add];have := mem_range.mp hj
  omega

theorem wide_meter (fact : HasDepth (2^m).factorial w) :
    Meter (2^m) (w-m) w (wideRows m) := by
  have sub : 2^m∣(2^m).factorial := Nat.dvd_factorial (Nat.two_pow_pos _) le_rfl
  have le : m≤w := by
    by_contra! lo
    exact fact.2 (dvd_trans (Nat.pow_dvd_pow _ lo) sub)
  have recd : Record (reports (2^m)) (wideRows m) (radius (wideRows m)) := by
    refine ⟨(reports_monic _).1,(reports_monic _).2.trans (wide_size m).symm,
      fun i hi => ?_,fun _ _ => le_rfl⟩
    have a := ((genuine _).level fact i _).mpr (wide_tests m w hi)
    exact dvd_trans (pow_dvd_pow _ (by omega : rent (wideRows m) i+radius (wideRows m) i≤rent (wideRows m) i+radius (wideRows m) i-w+w)) a
  refine ⟨Nat.two_pow_pos _,fact,by rw [Nat.log2_two_pow,Nat.sub_add_cancel le],
    wide_size _,?_,fun _ hi => wide_tests m w hi⟩
  intro i hi
  have := recd.floor (scaled_all _ fact) hi
  have := wide_radius hi
  omega

theorem zero_iff_power (k : ℕ) :
    (∃ a w s, Meter k a w s ∧ billBits s w=0) ↔ ∃ m : ℕ, k=2^m := by
  constructor
  · rintro ⟨_,_,_,H,h⟩;exact (all_free_iff H).mp h
  · rintro ⟨m,rfl⟩
    have H := wide_meter (m:=m) (true_depth (Nat.factorial_pos _))
    exact ⟨_,_,_,H,(all_free_iff H).mpr ⟨m,rfl⟩⟩

theorem free137 : (freeSet short137 134).card=32 := by
  rw [free_count short_complete]
  decide +kernel

theorem free137_other (H : Meter 137 127 134 s) :
    (freeSet s 134).card=32 := by
  rw [free_count H,←free_count short_complete,free137]

end Window.Addresses
