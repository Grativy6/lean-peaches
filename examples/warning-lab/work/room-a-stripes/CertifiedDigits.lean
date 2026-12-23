import Prefix
import Mathlib.Tactic.Ring

noncomputable section
namespace Stripes
open Polynomial

/-- The statement is over the integer polynomial itself. The coefficient
    computation only needs the first four powers of the translated variable. -/
def Exhibits (f : ℤ[X]) (v : ℕ) (R : ℤ[X]) :=
  ∃ g : ℤ[X], f = C ((2:ℤ)^v)*(R+C 2*g)

theorem from_coeff {f R : ℤ[X]} {v : ℕ}
    (h : ∀ i, f.coeff i % (2:ℤ)^(v+1) = R.coeff i * 2^v) : Exhibits f v R := by
  have dv : C ((2:ℤ)^(v+1)) ∣ f-C ((2:ℤ)^v)*R := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    rw [coeff_sub,coeff_C_mul,mul_comm,← h i]
    exact ⟨_,sub_eq_iff_eq_add'.mpr (Int.emod_add_mul_ediv _ _).symm⟩
  obtain ⟨g,hg⟩ := dv
  refine ⟨g,?_⟩
  rw [pow_succ,C_mul] at hg
  rw [sub_eq_iff_eq_add.mp hg]
  ring

theorem recognized {k a d n v c0 c1 c2 c3 : ℕ}
    (h : small k a d n v c0 c1 c2 c3 = true)
    {R : ℤ[X]} (code : first R = ⟨c0,c1,c2,c3⟩) (size : R.natDegree < 4) :
    Exhibits (onDisk a d (segment k n)) v R := by
  simp only [small,link,first,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ok,a0⟩,a1⟩,a2⟩,a3⟩ := h
  simp only [first, Four.mk.injEq] at code
  obtain ⟨r0,r1,r2,r3⟩ := code
  apply from_coeff
  intro i
  by_cases more : 4 ≤ i
  · rw [coeff_eq_zero_of_natDegree_lt (size.trans_le more),zero_mul]
    exact Int.emod_eq_zero_of_dvd (tail a (segment k n) ok more)
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with h|h|h|h
  · rwa [h,r0]
  · rwa [h,r1]
  · rwa [h,r2]
  · rwa [h,r3]

theorem square_digit {k a d n v : ℕ} (h : small k a d n v 0 0 1 0 = true) :
    Exhibits (onDisk a d (segment k n)) v (X^2) :=
  recognized h (by norm_num [first,coeff_X_pow]) (by simp)

theorem unit_digit {k a d n v : ℕ} (h : small k a d n v 1 0 0 0 = true) :
    Exhibits (onDisk a d (segment k n)) v 1 :=
  recognized h (by norm_num [first,coeff_one]) (by simp)

theorem two_cells (k n a d v u z : ℕ) (parent : small k a d n v 0 0 1 0 = true)
    (left : small k a (d+1) n u 1 0 0 0 = true)
    (right : small k (a+2^d) (d+1) n z 1 0 0 0 = true) :
    Exhibits (onDisk a d (segment k n)) v (X^2) ∧
    Exhibits (onDisk a (d+1) (segment k n)) u 1 ∧
    Exhibits (onDisk (a+2^d) (d+1) (segment k n)) z 1 :=
  ⟨square_digit parent,unit_digit left,unit_digit right⟩

theorem even_certificate :
    Exhibits (onDisk 138 8 (segment K 15)) 23 (X^2) ∧
    Exhibits (onDisk 138 9 (segment K 15)) 24 1 ∧
    Exhibits (onDisk 394 9 (segment K 15)) 23 1 :=
  two_cells K 15 138 8 23 24 23 even_K even_left even_right

theorem odd_certificate :
    Exhibits (onDisk 99 54 (segment K 104)) 201 (X^2) ∧
    Exhibits (onDisk 99 55 (segment K 104)) 202 1 ∧
    Exhibits (onDisk (99+2^54) 55 (segment K 104)) 201 1 :=
  two_cells K 104 99 54 201 202 201 odd_K odd_left odd_right

end Stripes
