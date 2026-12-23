import ChildPrice

noncomputable section
namespace Stripes.Continue
open Polynomial Density Seeds

variable {P Q : ℤ[X]} {h i v m : ℕ}

/-- After removing the parent content, the first digit at i has
    vanished exactly when the reduction contains its linear factor. -/
theorem digit_factor (eq : P=C ((2:ℤ)^h)*Q) (i : ℕ) :
    (2:ℤ)^(h+1) ∣ P.eval (i:ℤ) ↔ X-C (red (i:ℤ)) ∣ Q.map red := by
  rw [eq,eval_mul,eval_C,pow_succ,mul_dvd_mul_iff_left (by simp : (2:ℤ)^h ≠ 0),
    dvd_iff_isRoot,IsRoot,eval_map_apply,red_zero]

theorem unit_child (eq : P=C ((2:ℤ)^h)*Q) (clear : ¬(2:ℤ)^(h+1) ∣ P.eval (i:ℤ)) :
    degree2 (onDisk i 1 P)=0 := by
  have fail := mt (digit_factor eq i).mpr clear
  rw [eq,disk_mul,show onDisk i 1 (C ((2:ℤ)^h))=C ((2:ℤ)^h) by simp [onDisk],
    degree2_scalar]
  by_contra! pos
  exact fail (dvd_trans (dvd_pow_self _ pos) (child_factor Q i))

theorem two_digits (layer : Layer P h 2)
    (l : (2:ℤ)^(h+1) ∣ P.eval (0:ℕ)) (r : (2:ℤ)^(h+1) ∣ P.eval (1:ℕ)) :
    degree2 (onDisk 0 1 P)=1 ∧ degree2 (onDisk 1 1 P)=1 := by
  have split := split_step P
  rw [layer.degree] at split
  obtain ⟨Q,eq,live,deg⟩ := layer
  have ne : Q≠0 := fun bad => live (by rw [bad,Polynomial.map_zero])
  have first := (digit_factor eq 0).mp l
  have second := (digit_factor eq 1).mp r
  have fixed (i : ℕ) : degree2 (onDisk i 1 P)=degree2 (onDisk i 1 Q) := by
    rw [eq,disk_mul,show onDisk i 1 (C ((2:ℤ)^h))=C ((2:ℤ)^h) by simp [onDisk],
      degree2_scalar]
  have left : degree2 (onDisk 0 1 P) ≠ 0 := by
    rw [fixed]
    intro zero
    have extra := skip_one ne 0 (by rw [zero,pow_one];exact first)
    have next := factors_bound (b:=1) live extra (by rw [pow_one];exact second)
    omega
  have right : degree2 (onDisk 1 1 P) ≠ 0 := by
    rw [fixed]
    intro zero
    have extra := skip_one ne 1 (by rw [zero,pow_one];exact second)
    have next := factors_bound (a:=1) live (by rw [pow_one];exact first) extra
    omega
  omega

/-- A child that carries both degrees gains exactly two powers
    of two in its content. -/
theorem retained (layer : Layer P h 2) (keeps : degree2 (onDisk i 1 P)=2) :
    Layer (onDisk i 1 P) (h+2) 2 := by
  obtain ⟨v,child⟩ := degree2_spec (disk_nonzero layer.nonzero i 1)
  obtain ⟨Q,eq,live,deg⟩ := layer
  have ne : Q≠0 := fun bad => live (by rw [bad,Polynomial.map_zero])
  obtain ⟨cost,below⟩ := degree2_spec (disk_nonzero ne i 1)
  have := child_bound eq child below
  have := child_minimum below
  have le : cost ≤ 2 := by
    by_contra! more
    apply translated_top live deg i
    exact dvd_trans (pow_dvd_pow _ more) ((C_dvd_iff_dvd_coeff _ _).mp below.divides _)
  rwa [keeps,show v=h+2 by omega] at child

/-- L and R record the first extra digit. LL and RR record the
    second one. This relation retains which child carries the pair. -/
inductive Branch (L R LL RR : Prop) : ℕ → ℕ → Prop
  | none (l : ¬L) (r : ¬R) : Branch L R LL RR 0 0
  | separate (l : L) (r : R) : Branch L R LL RR 1 1
  | left (l : L) (r : ¬R) (deep : LL) : Branch L R LL RR 2 0
  | right (l : ¬L) (r : R) (deep : RR) : Branch L R LL RR 0 2
  | shortLeft (l : L) (r : ¬R) (low : ¬LL) : Branch L R LL RR 0 0
  | shortRight (l : ¬L) (r : R) (low : ¬RR) : Branch L R LL RR 0 0

theorem branch (layer : Layer P h 2) :
    Branch ((2:ℤ)^(h+1) ∣ P.eval (0:ℕ)) ((2:ℤ)^(h+1) ∣ P.eval (1:ℕ))
      ((2:ℤ)^(h+2) ∣ P.eval (0:ℕ)) ((2:ℤ)^(h+2) ∣ P.eval (1:ℕ))
      (degree2 (onDisk 0 1 P)) (degree2 (onDisk 1 1 P)) := by
  have le := split_step P
  have no := no_single_step P
  rw [layer.degree] at le no
  obtain ⟨Q,eq,_⟩ := (show Layer P h 2 from layer)
  by_cases l : (2:ℤ)^(h+1) ∣ P.eval (0:ℕ)
  · by_cases r : (2:ℤ)^(h+1) ∣ P.eval (1:ℕ)
    · obtain ⟨L,R⟩ := two_digits layer l r
      rw [L,R]
      exact .separate l r
    · have zero := unit_child (i:=1) eq r
      have t := child_test (i:=0) (by decide) layer (by omega)
      rw [zero]
      by_cases yes : (2:ℤ)^(h+2) ∣ P.eval (0:ℕ)
      · rw [show degree2 (onDisk 0 1 P)=2 by omega]
        exact .left l r yes
      rw [t.mpr yes]
      exact .shortLeft l r yes
  · have zero := unit_child (i:=0) eq l
    rw [zero]
    by_cases r : (2:ℤ)^(h+1) ∣ P.eval (1:ℕ)
    · have t := child_test (i:=1) (by decide) layer (by omega)
      by_cases yes : (2:ℤ)^(h+2) ∣ P.eval (1:ℕ)
      · rw [show degree2 (onDisk 1 1 P)=2 by omega]
        exact .right l r yes
      rw [t.mpr yes]
      exact .shortRight l r yes
    rw [unit_child (i:=1) eq r]
    exact .none l r

end Stripes.Continue
