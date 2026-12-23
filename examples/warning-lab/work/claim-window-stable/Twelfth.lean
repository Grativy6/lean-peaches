import ExamplesStable
import ForkFlow

namespace Window.Census
open Window.K Window.Cover

theorem before : (rows 14 11 0).card = 124 := by
  rw [←now_exact]
  decide +kernel

theorem after_zero : (rows 14 12 0).card = 60 :=
  settled14.2.1 12 le_rfl 0 (dvd_zero _)

theorem after_one : (rows 14 12 2048).card = 188 := by
  have h := fork 14 11 0 (by decide)
  rw [show 11+1=(12:ℕ) by decide,before,after_zero,show 0+2^11=2048 by decide] at h
  omega

theorem allocation :
    mixed 14 11 0 = 2 ∧ locked 14 11 0 = 29 ∧ locked 14 11 2048 = 93 := by
  have h := child_formula 14 11 0 (by decide) (by decide)
  have g := child_formula 14 11 2048 (by decide) (by decide)
  have z : 2^zeros (14:ℕ).log2.succ 14 = 2 := by decide +kernel
  change 2^zeros ((14:ℕ).log2+1) 14 = 2 at z
  rw [after_zero,z] at h
  rw [after_one,z] at g
  rw [mixed_formula _ _ _ (by decide) (by decide),z]
  omega

theorem twelve_cost (bits : ℕ) :
    (Given 14 11 0 bits ↔ 7 ≤ bits) ∧
    (Given 14 12 0 bits ↔ 6 ≤ bits) ∧
    (Given 14 12 2048 bits ↔ 8 ≤ bits) := by
  rw [given_iff 14 10 _ _ (by decide),given_iff 14 11 0 _ (by decide),
    given_iff 14 11 2048 _ (by decide),before,after_zero,after_one,
    ←width_iff,←width_iff,←width_iff]
  rw [show width 124=7 by decide,show width 60=6 by decide,show width 188=8 by decide]
  simp

theorem fourteen_permanent (b y bits : ℕ) (lo : 12 ≤ b) (zero : 4096 ∣ y) :
    (rows 14 b y).card = 60 ∧ (Given 14 b y bits ↔ 6 ≤ bits) := by
  refine ⟨settled14.2.1 b lo y zero,?_⟩
  rw [settled_price settled14 (by decide) _ _ _ lo zero,show width 60=6 by decide]

theorem seven_permanent (b y bits : ℕ) (lo : 9 ≤ b) (zero : 512 ∣ y) :
    (rows 7 b y).card = 167 ∧ (Given 7 b y bits ↔ 8 ≤ bits) := by
  refine ⟨settled7.2.1 b lo y zero,?_⟩
  rw [settled_price settled7 (by decide) _ _ _ lo zero,show width 167=8 by decide]

theorem eighteen_permanent (b y bits : ℕ) (lo : 10 ≤ b) (zero : 1024 ∣ y) :
    (rows 18 b y).card = 168 ∧ (Given 18 b y bits ↔ 8 ≤ bits) := by
  refine ⟨settled18.2.1 b lo y zero,?_⟩
  rw [settled_price settled18 (by decide) _ _ _ lo zero,show width 168=8 by decide]

theorem three_permanent (b y bits : ℕ) (lo : 6 ≤ b) (zero : 64 ∣ y) :
    (rows 3 b y).card = 17 ∧ (Given 3 b y bits ↔ 5 ≤ bits) := by
  refine ⟨settled3.2.1 b lo y zero,?_⟩
  rw [settled_price settled3 (by decide) _ _ _ lo zero,show width 17=5 by decide]

end Window.Census
