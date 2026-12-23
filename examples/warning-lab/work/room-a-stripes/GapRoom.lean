import BinomialRoom

namespace Stripes.Center
open Lift Window.K

/-- The large-order hypothesis forces the unique central cutoff
    in an odd row. Both even rows and off-center odd rows are covered. -/
theorem only_center {a P M p g : ℕ} (pos : 0 < P)
    (bits : a < 2^p) (size : a ≤ 2*P^2*M)
    (near : p*(4*P*M+1) ≤ g) (far : p+a ≤ M+g) (low : g ≤ a)
    (B : ℕ) (prop : B < a) (dv : 2^g ∣ ways a B) : a=2*B+1 := by
  let c := a-1-B
  have total : B+c+1=a := by unfold c;omega
  have vals := complementary B c
  rw [total] at vals
  have other : 2^g ∣ ways a c := by
    rw [Nat.dvd_add_iff_right dv,vals]
    exact pow_dvd_pow _ low
  have go (b s : ℕ) (gap : 0 < s) (row : a=b+(b+s)+1)
      (l : 2^g ∣ ways a b) (r : 2^g ∣ ways a (b+s)) : False := by
    rcases lt_or_ge s (4*P*M) with small|space
    · exact near_contradiction (by omega) gap bits
        ((Nat.mul_le_mul_left _ (by omega : s+2 ≤ 4*P*M+1)).trans near) l r
    · exact far_contradiction row space size pos bits far l
  rcases lt_trichotomy B c with lt|eq|gt
  · exact (go B (c-B) (by omega) (by omega) dv (by rwa [Nat.add_sub_of_le lt.le])).elim
  · omega
  · exact (go c (B-c) (by omega) (by omega) other (by rwa [Nat.add_sub_of_le gt.le])).elim

def margin (A m : ℕ) := A/(256*(m+1)^2)
def request (A m : ℕ) := A-2*margin A m-3*m

theorem cube_room {m : ℕ} (large : 24 ≤ m) : 1024*(m+1)^3 ≤ 2^m := by
  induction m,large using Nat.le_induction with
  | base => decide
  | succ n ge ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ge
    nlinarith [Nat.zero_le (v^2),Nat.zero_le (v^3)]

theorem scalar_room {m A : ℕ} (large : 24 ≤ m) (low : 2^m ≤ A) :
    let J := margin A m
    let P := 16*(m+1)
    let M := 2*J+4*m+1
    A ≤ 2*P^2*M ∧ (m+1)*(4*P*M+1) ≤ request A m ∧
    m+1+A ≤ M+request A m ∧ 2*J+8*m < A := by
  dsimp only
  let J := margin A m
  have c := (cube_room large).trans low
  have pos : 0 < 256*(m+1)^2 := by positivity
  have lo : 256*(m+1)^2*J ≤ A := Nat.mul_div_le _ _
  have hi : A < (J+1)*(256*(m+1)^2) := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have jle : 256*J ≤ A := by
    apply le_trans _ lo
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have small : 2*J+8*m < A := by nlinarith [Nat.zero_le (m^3)]
  have ne : (m+1)*(4*(16*(m+1))*(2*J+4*m+1)+1)+2*J+3*m ≤ A := by
    nlinarith only [lo,c,jle,Nat.zero_le (m^2),Nat.zero_le m]
  have size : A ≤ 2*(16*(m+1))^2*(2*J+4*m+1) := by
    nlinarith only [hi,lo,c,Nat.zero_le m,Nat.zero_le (m^2),Nat.zero_le (m^3),
      Nat.zero_le (m*J),Nat.zero_le (m^2*J),Nat.zero_le J]
  change _ ∧ _ ≤ A-2*J-3*m ∧ _ ≤ 2*J+4*m+1+(A-2*J-3*m) ∧ _
  have fits : (m+1)*(4*(16*(m+1))*(2*J+4*m+1)+1) ≤ A-2*J-3*m := by omega
  exact ⟨size,fits,by omega,small⟩

theorem forced_center {m A b : ℕ} (large : 24 ≤ m) (low : 2^m ≤ A)
    (high : A < 2^(m+1)) (below : b < A)
    (paid : 2^(request A m) ∣ ways A b) : A=2*b+1 := by
  obtain ⟨size,near,far,_⟩ := scalar_room large low
  exact only_center (by positivity : 0 < 16*(m+1)) high size near far
    (by unfold request;omega) b below paid

end Stripes.Center
