import CertifiedDigits
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/- The degree after dividing out the common power of 2 and reducing
   modulo 2. Unlike the ordinary degree, this number may drop on a split. -/
noncomputable section
namespace Stripes
open Polynomial

abbrev F := ZMod 2
def red : ℤ →+* F := Int.castRingHom F

theorem red_zero (x : ℤ) : red x = 0 ↔ 2 ∣ x := by
  change (x : ZMod 2) = 0 ↔ _
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd x 2

theorem binary_zero (P : ℤ[X]) : P.map red = 0 ↔ C 2 ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    rw [← red_zero,← coeff_map,h,coeff_zero]
  · intro h
    ext i
    rw [coeff_map, coeff_zero,red_zero]
    exact h i

def Layer (P : ℤ[X]) (h n : ℕ) : Prop :=
  ∃ f : ℤ[X], P=C ((2:ℤ)^h)*f ∧ f.map red ≠ 0 ∧ (f.map red).natDegree=n

theorem Layer.nonzero {P : ℤ[X]} {h n : ℕ} (q : Layer P h n) : P ≠ 0 := by
  obtain ⟨f,hf,non,_⟩ := q
  rw [hf]
  exact mul_ne_zero (by simp) (fun h => non (by rw [h,Polynomial.map_zero]))

theorem order_bound {i : ℕ} {P : ℤ[X]} (ne : P ≠ 0)
    (h : C ((2:ℤ)^i) ∣ P) : i ≤ P.leadingCoeff.natAbs := by
  have d := (C_dvd_iff_dvd_coeff _ _).mp h P.natDegree
  have x := Int.natAbs_dvd_natAbs.mpr d
  rw [Int.natAbs_pow] at x
  have y : 2^i ≤ P.leadingCoeff.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr ne)) x
  exact Nat.lt_two_pow_self.le.trans y

theorem has_layer {P : ℤ[X]} (ne : P ≠ 0) : ∃ n h, Layer P h n := by
  classical
  let Q := fun i : ℕ => C ((2:ℤ)^i) ∣ P
  let b := P.leadingCoeff.natAbs
  let h := Nat.findGreatest Q b
  have low : Q 0 := by simp [Q]
  have dv : Q h := Nat.findGreatest_spec (Nat.zero_le _) low
  obtain ⟨f,hf⟩ := dv
  refine ⟨(f.map red).natDegree,h,f,hf,?_,rfl⟩
  intro empty
  obtain ⟨g,gf⟩ := (binary_zero f).mp empty
  have too : Q (h+1) := by
    refine ⟨g,?_⟩
    rw [hf,gf,pow_succ,C_mul,mul_assoc]
  exact Nat.findGreatest_is_greatest (P:=Q) (show h < h+1 by omega)
    (order_bound ne too) too

theorem Layer.order {P : ℤ[X]} {h n : ℕ} (q : Layer P h n) {v : ℕ}
    (dv : C ((2:ℤ)^v) ∣ P) : v ≤ h := by
  by_contra! bad
  obtain ⟨f,eq,hf,_⟩ := q
  have low : C ((2:ℤ)^(h+1)) ∣ P :=
    dvd_trans (map_dvd C (pow_dvd_pow (2:ℤ) bad)) dv
  rw [eq,pow_succ,C_mul,mul_dvd_mul_iff_left (by simp : C ((2:ℤ)^h) ≠ 0)] at low
  exact hf ((binary_zero _).mpr low)

theorem Layer.divides {P : ℤ[X]} {h n : ℕ} (q : Layer P h n) : C ((2:ℤ)^h) ∣ P := by
  obtain ⟨f,eq,_⟩ := q
  exact ⟨f,eq⟩

theorem Layer.unique {P : ℤ[X]} {h n i j : ℕ} (q : Layer P h n) (t : Layer P i j) :
    h=i ∧ n=j := by
  have eq := le_antisymm (t.order q.divides) (q.order t.divides)
  subst i
  obtain ⟨f,ef,_,df⟩ := q
  obtain ⟨g,eg,_,dg⟩ := t
  have fg : f=g := mul_left_cancel₀ (by simp : C ((2:ℤ)^h) ≠ 0) (ef.symm.trans eg)
  exact ⟨rfl,by rw [← df,← dg,fg]⟩

def degree2 (P : ℤ[X]) : ℕ :=
  if h : P = 0 then 0 else (has_layer h).choose

theorem degree2_spec {P : ℤ[X]} (ne : P ≠ 0) : ∃ h, Layer P h (degree2 P) := by
  rw [degree2,dite_eq_right ne]
  exact (has_layer ne).choose_spec

theorem Layer.degree {P : ℤ[X]} {h n : ℕ} (q : Layer P h n) : degree2 P = n := by
  obtain ⟨m,p⟩ := degree2_spec q.nonzero
  exact (p.unique q).2

theorem Layer.mul {P Q : ℤ[X]} {h n i j : ℕ} (q : Layer P h n) (r : Layer Q i j) :
    Layer (P*Q) (h+i) (n+j) := by
  obtain ⟨f,ef,nf,df⟩ := q
  obtain ⟨g,eg,ng,dg⟩ := r
  refine ⟨f*g,?_,?_,?_⟩
  · rw [ef,eg,pow_add,C_mul]; ring
  · rw [Polynomial.map_mul]; exact mul_ne_zero nf ng
  · rw [Polynomial.map_mul, natDegree_mul nf ng,df,dg]

theorem Layer.add_high {P Q : ℤ[X]} {h n : ℕ} (q : Layer P h n)
    (dv : C ((2:ℤ)^(h+1)) ∣ Q) : Layer (P+Q) h n := by
  obtain ⟨f,ef,nf,df⟩ := q
  obtain ⟨g,eg⟩ := dv
  have same : (f+C 2*g).map red = f.map red := by
    rw [Polynomial.map_add,(binary_zero _).mpr (dvd_mul_right _ _),add_zero]
  refine ⟨f+C 2*g,?_,same.symm ▸ nf,?_⟩
  · rw [ef,eg,pow_succ,C_mul]; ring
  · rw [same,df]

theorem from_digit {P R : ℤ[X]} {v : ℕ} (cert : Exhibits P v R)
    (nz : R.map red ≠ 0) : Layer P v (R.map red).natDegree := by
  obtain ⟨g,eq⟩ := cert
  have same : (R+C 2*g).map red = R.map red := by
    rw [Polynomial.map_add,(binary_zero _).mpr (dvd_mul_right _ _),add_zero]
  exact ⟨_,eq,by rw [same];exact nz,by rw [same]⟩

end Stripes
