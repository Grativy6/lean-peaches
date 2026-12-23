import Propagation

noncomputable section
namespace Stripes
open Polynomial

theorem square_layer {f : ℤ[X]} {h : ℕ} (q : Exhibits f h (X^2)) : Layer f h 2 := by
  have m := from_digit q (by simp)
  simpa using m

theorem unit_layer {f : ℤ[X]} {h : ℕ} (q : Exhibits f h 1) : Layer f h 0 := by
  have m := from_digit q (by simp)
  simpa using m

theorem double_criterion {a d n h i j k : ℕ}
    (p : Exhibits (onDisk a d (segment k n)) h (X^2))
    (l : Exhibits (onDisk a (d+1) (segment k n)) i 1)
    (r : Exhibits (onDisk (a+2^d) (d+1) (segment k n)) j 1)
    (p0 : h+d ≤ totalCost a d n+n)
    (l0 : i+(d+1) ≤ totalCost a (d+1) n+n)
    (r0 : j+(d+1) ≤ totalCost (a+2^d) (d+1) n+n)
    (size : n ≤ k) : SplitAt (segment k k) a d 2 := by
  have A := square_layer p
  have B := unit_layer l
  have G := unit_layer r
  apply persists (ready_of_layer A p0) (ready_of_layer B l0) (ready_of_layer G r0) _ size
  rw [SplitAt,A.degree,B.degree,G.degree]

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem even_split : SplitAt (segment K K) 138 8 2 := by
  exact double_criterion (n:=15) even_certificate.1 even_certificate.2.1
    even_certificate.2.2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem odd_split : SplitAt (segment K K) 99 54 2 := by
  exact double_criterion (n:=104) odd_certificate.1 odd_certificate.2.1
    odd_certificate.2.2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lost_at {P : ℤ[X]} {a d m : ℕ} (h : SplitAt P a d m) :
    m ≤ gap (onDisk a d P) := by
  apply local_loss
  simpa only [SplitAt,nesting,mul_zero,mul_one,add_zero] using h

theorem descend (P : ℤ[X]) (i b n : ℕ) :
    onDisk b n (onDisk i 1 P) = onDisk (i+2*b) (n+1) P := by
  simp only [onDisk,comp_assoc,add_comp,C_comp,mul_comp,X_comp,pow_one]
  push_cast
  simp only [C_add,C_mul,C_pow]
  congr 1
  ring

theorem both_gaps {P : ℤ[X]} (left : SplitAt P 138 8 2) (right : SplitAt P 99 54 2) :
    4 ≤ gap P := by
  have l := along (onDisk 0 1 P) 69 7 (by decide)
  have r := along (onDisk 1 1 P) 49 53 (by decide)
  rw [descend] at l r
  have a : 2 ≤ gap (onDisk 0 1 P) := (lost_at left).trans l
  have b : 2 ≤ gap (onDisk 1 1 P) := (lost_at right).trans r
  exact le_trans (Nat.add_le_add a b) (gap_step _)

theorem segment_degree (k n : ℕ) : (segment k n).natDegree ≤ n := by
  have h (i : ℕ) : (base i).natDegree ≤ i+1 := by
    induction i with
    | zero => simp [base]
    | succ i ih =>
      rw [base]
      exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C];omega)
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment]
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by rw [natDegree_X_sub_C];omega))
      ((natDegree_C_mul_le _ _).trans (h n))

theorem ordinary_bound (P : ℤ[X]) : degree2 P ≤ P.natDegree := by
  by_cases ne : P=0
  · simp [ne,degree2_zero]
  obtain ⟨v,Q,eq,nz,h⟩ := degree2_spec ne
  rw [← h,eq,natDegree_C_mul (by simp : (2:ℤ)^v ≠ 0)]
  exact natDegree_map_le

/-- Local computations certify a deficit of at least four, without a full tree. -/
theorem four_missing_segment : (points (segment K K)).card + 4 ≤ K := by
  have h := both_gaps even_split odd_split
  have e := (ordinary_bound _).trans (segment_degree K K)
  unfold gap at h
  omega

end Stripes
