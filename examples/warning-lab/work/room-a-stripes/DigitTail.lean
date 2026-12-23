import MomentTests

noncomputable section
namespace Stripes.Moments
open Polynomial Window.Settling Density Frequency

variable {k a d n l r u v : ℕ} {P Q R S : ℤ[X]}

/-- Preserve two specified multiplicities in the primitive reduction. -/
structure Carries (P : ℤ[X]) (l r : ℕ) : Prop where
  live : P.map red ≠ 0
  zero : (X-C (red (0:ℤ)))^l ∣ P.map red
  one : (X-C (red (1:ℤ)))^r ∣ P.map red

theorem Carries.join {i j : ℕ} (old : Carries P l r) (new : Carries Q i j) :
    Carries (P*Q+C 2*S) (l+i) (r+j) := by
  have same : (P*Q+C 2*S).map red = P.map red*Q.map red := by
    rw [Polynomial.map_add,(binary_zero _).mpr (dvd_mul_right _ _),add_zero,Polynomial.map_mul]
  constructor
  · rw [same]; exact mul_ne_zero old.live new.live
  · rw [same,pow_add];exact mul_dvd_mul old.zero new.zero
  · rw [same,pow_add];exact mul_dvd_mul old.one new.one

theorem new_factor (eq : onDisk a d (pole n)=C ((2:ℤ)^v)*Q) (live : Q.map red ≠ 0) :
    Carries Q (degree2 (onDisk a (d+1) (pole n))) (degree2 (onDisk (a+2^d) (d+1) (pole n))) := by
  have word (j : ℕ) : degree2 (onDisk j 1 Q) = degree2 (onDisk (a+2^d*j) (d+1) (pole n)) := by
    rw [← nesting,eq,disk_mul,show onDisk j 1 (C ((2:ℤ)^v))=C ((2:ℤ)^v) by simp [onDisk],
        degree2_scalar]
  refine ⟨live,?_,?_⟩
  · simpa only [word,mul_zero,add_zero,Nat.cast_zero] using child_factor Q 0
  · simpa only [word,mul_one,Nat.cast_one] using child_factor Q 1

def Marks (k a d n : ℕ) : Prop :=
  ∃ (u : ℕ) (Q : ℤ[X]), onDisk a d (segment k n)=C ((2:ℤ)^u)*Q ∧
    Carries Q (samples n a (d+1)+1) (samples n (a+2^d) (d+1)+1)

theorem advance (lo : a < 2^d) (early : n < k) (late : tri d ≤ n) (old : Marks k a d n) :
    Marks k a d (n+1) := by
  obtain ⟨u,P,eq,Pdata⟩ := old
  have thisLayer : Layer (onDisk a d (segment k n)) u (P.map red).natDegree :=
    ⟨P,eq,Pdata.live,rfl⟩
  have shortAt := short lo late k
  rw [min_eq_right early.le] at shortAt
  obtain ⟨_,_,g,price,_⟩ := shortAt
  rw [← (thisLayer.unique g).1] at price
  obtain ⟨Q,qeq,qnz,_⟩ := pole_layer a d (n+1)
  let j := cost a d (n+1)
  have paid : (u+j)+d ≤ totalCost a d (n+1)+n := by rw [totalCost];unfold j;omega
  obtain ⟨S,small⟩ := error_bound k paid le_rfl
  refine ⟨u+j,P*Q+C 2*S,?_,?_⟩
  · rw [disk_next,eq,qeq,small,pow_succ,pow_add,C_mul,C_mul]
    unfold j
    ring
  · rw [sample_add (by rw [pow_succ];omega : a < 2^(d+1)),
        sample_add (by rw [pow_succ];omega : a+2^d < 2^(d+1)),add_right_comm _ _ 1,
        add_right_comm (samples n (a+2^d) _) _ 1]
    exact Pdata.join (new_factor qeq qnz)

theorem through_all (lo : a < 2^d) (start : Marks k a d (min k n)) (early : tri d ≤ n) :
    Marks k a d k := by
  by_cases small : k ≤ n
  · rwa [min_eq_left small] at start
  rw [min_eq_right (by omega : n ≤ k)] at start
  have go (j : ℕ) (fromN : n ≤ j) (toK : j ≤ k) : Marks k a d j := by
    induction j,fromN using Nat.le_induction with
    | base => exact start
    | succ i h ih => exact advance lo toK (early.trans h) (ih (by omega))
  exact go k (by omega) le_rfl

theorem marks_cleared (marks : Marks k a d k) :
    ∃ (w : ℕ) (Q : ℤ[X]), disk k a d = C ((2:ℤ)^w)*Q ∧ Q.map red ≠ 0 ∧
      (Q.map red).natDegree=size k a d ∧
      (X-C (red (0:ℤ)))^(samples k a (d+1)+1) ∣ Q.map red ∧
      (X-C (red (1:ℤ)))^(samples k (a+2^d) (d+1)+1) ∣ Q.map red := by
  obtain ⟨w,P,start,h⟩ := marks
  have eq : cleared k = C ((-1:ℤ)^k)*segment k k := by
    rw [clears,← mul_assoc,← C_mul,← mul_pow]
    simp
  let Q := C ((-1:ℤ)^k)*P
  have core : Q.map red = P.map red := by
    have bit : red (-1:ℤ)=1 := by decide
    rw [show Q=C ((-1:ℤ)^k)*P from rfl,Polynomial.map_mul,map_C,map_pow red,bit,one_pow,C_1,one_mul]
  have fact : disk k a d=C ((2:ℤ)^w)*Q := by
    rw [disk,eq,disk_mul,start,
      show onDisk a d (C ((-1:ℤ)^k))=C ((-1:ℤ)^k) by simp [onDisk]]
    unfold Q
    ring
  have keep : Q.map red ≠ 0 := core ▸ h.live
  have layer : Layer (disk k a d) w (Q.map red).natDegree := ⟨Q,fact,keep,rfl⟩
  refine ⟨w,Q,fact,keep,layer.degree.symm,?_⟩
  rw [core]
  exact ⟨h.zero,h.one⟩

end Stripes.Moments
