import CenterCheck

/-! The two components of the new test, separated and together. -/
noncomputable section
namespace RingLab.Mixture
open Real CleanPeaches.Layer

def wide (C : ℝ) : World := ⟨fun t => ω C (width 4 (1/2) t),by
  refine ⟨Unit,inferInstance,fun _ => C,fun _ => 4,fun _ => by norm_num,?_⟩
  funext t q
  simp [g]⟩

theorem wide_fails {C : ℝ} (pos : 0<C) : ¬peak (wide C) := by
  intro h
  have e := h 5 (by norm_num)
  change speedSq C (width 4 (1/2) 3) 5 ≤ speedSq C (width 4 (1/2) 3) 4 at e
  rw [show width 4 (1/2) 3=10 by norm_num [width],show (5:ℝ)=10/2 by norm_num] at e
  exact (not_le.mpr (unique (by norm_num) pos.ne' (by norm_num))) e

theorem center_only : OpenAt center (fun _ => ()) peak original := by
  have same : center original = center (wide (25/16)) := by
    rw [exact_reading.2, center_eq]
    change (1:ℝ)/64 = ω (25/16) (width 4 (1/2) 3) 0
    norm_num [ω,width]
  exact (that_does_not_follow (r:=fun _ => ()) (P:=peak) same rfl
    (sound certifies) (wide_fails (by norm_num))).1

theorem energy_only : OpenAt earlier (fun _ => ()) peak original := by
  have same : earlier original = earlier (wide (3/2)) := by
    rw [exact_reading.1]
    change π/128=pairing (ω (3/2) (width 4 (1/2) 1)) (ω (3/2) (width 4 (1/2) 1))
    rw [show width 4 (1/2) 1=6 by norm_num [width],
      (cross _ _ (by norm_num : (0:ℝ)<6) (by norm_num : (0:ℝ)<6)).2]
    ring
  exact (that_does_not_follow (r:=fun _ => ()) (P:=peak) same rfl
    (sound certifies) (wide_fails (by norm_num))).1

theorem same_field (F : World) (fee : earlier F=π/128) (axis : center F=1/64)
    (x y : ℝ) : horizontal F 3 x y=horizontal original 3 x y ∧
      vertical F 3 x y=vertical original 3 x y := by
  unfold horizontal vertical
  rcases eq_or_ne (x^2+y^2) 0 with h|h
  · have a : x=0 := by nlinarith
    have b : y=0 := by nlinarith
    simp [a,b]
  have r : 0<x^2+y^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  rw [restore F fee axis r, restore original exact_reading.1 exact_reading.2 r]
  exact ⟨rfl,rfl⟩

theorem two_clocks (S : Finset ℝ) :
    OpenAt (measured S) bills peak original ∧
    OpenAt earlier (fun _ => ()) peak original ∧
    OpenAt center (fun _ => ()) peak original ∧
    Permits center earlier peak original :=
  ⟨(still_open S).1,energy_only,center_only,certifies⟩

end RingLab.Mixture
