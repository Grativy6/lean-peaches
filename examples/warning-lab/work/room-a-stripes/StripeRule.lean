import StripeCongruence
import FourMissing

noncomputable section
namespace Stripes
open Polynomial

/-- At the cutoff the disk has degree two and both children have degree zero.
    These three reductions suffice for all cases investigated here. -/
def quadratic (b a d n h : ℕ) : Bool :=
  small b a d n h 0 0 1 0 || small b a d n h 1 0 1 0 || small b a d n h 1 1 1 0

theorem quadratic_layer {b a d n h : ℕ} (test : quadratic b a d n h) :
    Layer (onDisk a d (segment b n)) h 2 := by
  simp only [quadratic,Bool.or_eq_true] at test
  rcases test with (t|t)|t
  · exact square_layer (square_digit t)
  · have eq := recognized t (R:=1+X^2) (by norm_num [first,coeff_X_pow,coeff_one])
      (by apply (natDegree_add_le _ _).trans_lt; simp)
    have deg : (((1+X^2:ℤ[X]).map red)).natDegree=2 := by
      simp only [Polynomial.map_add,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X]
      rw [natDegree_add_eq_right_of_natDegree_lt (by simp)]
      simp
    exact deg ▸ from_digit eq (fun bad => by rw [bad,natDegree_zero] at deg; contradiction)
  · have eq := recognized t (R:=1+X+X^2) (by norm_num [first,coeff_X_pow,coeff_one,coeff_X])
      (by apply (natDegree_add_le _ _).trans_lt; simp)
    have deg : (((1+X+X^2:ℤ[X]).map red)).natDegree=2 := by
      simp only [Polynomial.map_add,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X]
      rw [natDegree_add_eq_right_of_natDegree_lt (by simp)]
      simp
    exact deg ▸ from_digit eq (fun bad => by rw [bad,natDegree_zero] at deg; contradiction)

/-- All checks on the representative b are finite. The resulting split
    holds at every k with that remainder modulo 2^e. -/
def testClass (b e a d n h i j : ℕ) : Bool :=
  decide (n ≤ b) && quadratic b a d n h &&
  small b a (d+1) n i 1 0 0 0 && small b (a+2^d) (d+1) n j 1 0 0 0 &&
  preserves e a d n h && preserves e a (d+1) n i && preserves e (a+2^d) (d+1) n j

theorem class_split {b e a d n h i j k : ℕ} (test : testClass b e a d n h i j)
    (rem : k % 2^e = b) : SplitAt (segment k k) a d 2 := by
  simp only [testClass,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨⟨le,p⟩,l⟩,r⟩,pp⟩,ll⟩,rr⟩ := test
  have eq : 2^e*(k/2^e)+b=k := by rw [←rem,Nat.div_add_mod]
  have dv : 2^e ∣ 2^e*(k/2^e) := dvd_mul_right _ _
  obtain ⟨hp,P⟩ := transfer dv (quadratic_layer p) pp
  obtain ⟨hl,L⟩ := transfer dv (unit_layer (unit_digit l)) ll
  obtain ⟨hr,R⟩ := transfer dv (unit_layer (unit_digit r)) rr
  rw [eq] at hp P hl L hr R
  apply persists hp hl hr _ (by omega)
  rw [SplitAt,P,L,R]

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem class_K : testClass K 53 99 54 104 201 202 201 := by decide +kernel
theorem class_334 : testClass 334 9 138 8 15 23 24 23 := by decide +kernel

theorem two_classes {k : ℕ} (rem : k % 2^53 = K) : 4 ≤ gap (segment k k) := by
  have low : k % 2^9 = 334 := by
    rw [← Nat.mod_mod_of_dvd k (show 2^9 ∣ 2^53 from pow_dvd_pow _ (by decide)),rem]
    decide
  exact both_gaps (class_split class_334 low) (class_split class_K rem)

end Stripes
