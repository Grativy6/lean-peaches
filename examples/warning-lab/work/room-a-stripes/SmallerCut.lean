import TiltedRow

namespace Stripes.Center
open Window.K

variable {m A b p s g j : ℕ}

theorem sixteen (big : 16 ≤ m) : 256*(m+1)^2*(3*m+4) ≤ 61*2^m := by
  induction m,big using Nat.le_induction with
  | base => decide
  | succ i ge ih =>
    rw [pow_succ 2 i,← mul_assoc 61]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ge
    nlinarith [Nat.zero_le (x^2),Nat.zero_le (x^3)]

theorem sixteen_room (big : 16 ≤ m) (low : 2^m ≤ A) :
    (4*(m+1)^2+2)*(2*margin A m+3*m)+8*(m+1)^2 ≤ A := by
  let X := margin A m
  have le : 256*(m+1)^2*X ≤ A := Nat.mul_div_le _ _
  have h := (sixteen big).trans (Nat.mul_le_mul_left 61 low)
  have z : (4*(m+1)^2+2)*(2*X) ≤ 12*(m+1)^2*X := by
    nlinarith [Nat.zero_le (m*X),Nat.zero_le (m^2*X)]
  have gap : (4*(m+1)^2+2)*(3*m)+8*(m+1)^2 ≤ 4*(m+1)^2*(3*m+4) := by
    nlinarith
  change (4*(m+1)^2+2)*(2*X+3*m)+8*(m+1)^2 ≤ A
  rw [mul_add _ (2*X)]
  nlinarith only [h,le,z,gap]

theorem cover_cost (pos : 0 < p) (price : (4*p^2+2)*j+8*p^2 ≤ A)
    (row : A=b+(b+s)+1) (large : A-j < p*(s+2)) :
    A+(b/(2*p^2)+1) ≤ A-j+(s+1)/(2*p) := by
  have above := Nat.lt_mul_div_succ (s+1) (by positivity : 0 < 2*p)
  have lower := Nat.mul_le_mul_left p (show s+2 ≤ 2*p*((s+1)/(2*p)+1) from above)
  have small := Nat.mul_div_le b (2*p^2)
  have within : j ≤ A := by nlinarith
  have h : A < p*(s+2)+j := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*p^2)
  rw [Nat.mul_add, Nat.mul_add (4*p^2) (A-j),Nat.mul_sub]
  have bound := Nat.mul_le_mul_left (4*p^2) within
  have eq := Nat.sub_add_cancel bound
  nlinarith only [lower,small,h,eq,row,price,Nat.zero_le s]

theorem center_sixteen (big : 16 ≤ m) (low : 2^m ≤ A) (high : A < 2^(m+1))
    (below : b < A) (paid : 2^(request A m) ∣ ways A b) : A=2*b+1 := by
  let c := A-1-b
  have total : b+c+1=A := by unfold c;omega
  have vals := complementary b c
  rw [total] at vals
  have other : 2^(request A m) ∣ ways A c := by
    rw [Nat.dvd_add_iff_right paid,vals]
    exact pow_dvd_pow _ (by unfold request;omega)
  have no (x y : ℕ) (pos : 0 < y) (row : A=x+(x+y)+1)
      (l : 2^(request A m) ∣ ways A x) (r : 2^(request A m) ∣ ways A (x+y)) : False := by
    by_cases near : (m+1)*(y+2) ≤ request A m
    · exact Lift.near_contradiction (by omega) pos high near l r
    have long := cover_cost (p:=m+1) (Nat.succ_pos m) (sixteen_room big low) row
      (by unfold request at near;omega)
    rw [← Nat.sub_sub] at long
    exact tilted_bound row (Nat.succ_pos m) (Nat.mul_div_le _ _)
      (Nat.lt_mul_div_succ _ (by positivity)).le long l
  rcases lt_trichotomy b c with lt|eq|gt
  · exact (no b (c-b) (by omega) (by omega) paid (by rwa [Nat.add_sub_of_le lt.le])).elim
  · omega
  · exact (no c (b-c) (by omega) (by omega) other (by rwa [Nat.add_sub_of_le gt.le])).elim

end Stripes.Center
