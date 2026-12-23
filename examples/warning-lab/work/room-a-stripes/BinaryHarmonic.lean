import BinarySum

noncomputable section
namespace Stripes.Binary
open Center Seven SquareTest Finset

variable {n l r s : ℕ}

theorem peel (n : ℕ) : harmonic (n+1)=harmonic n+1/((n:ℚ)+1) := by
  rw [harmonic,harmonic,sum_range_succ]

theorem halve_even (n : ℕ) : harmonic (2*n) = harmonic n/2+odds n := by
  induction n with
  | zero => simp [harmonic,odds]
  | succ n ih =>
    rw [Nat.mul_succ,peel,peel,ih,peel,odds,odds,sum_range_succ,denom]
    push_cast
    field_simp
    ring

theorem halve_all (n : ℕ) :
    harmonic n = harmonic (n/2)/2+odds ((n+1)/2) := by
  by_cases even : 2*(n/2)=n
  · conv_lhs => rw [← even,halve_even]
    rw [show (n+1)/2=n/2 by omega]
  conv_lhs => rw [show n=2*(n/2)+1 by omega,peel,halve_even]
  rw [show (n+1)/2=n/2+1 by omega,odds,odds,sum_range_succ,denom,add_assoc]
  push_cast
  rfl

theorem odds_whole (n : ℕ) : High (odds n) 0 :=
  High.sum fun j _ => (one_exact.div (odds_exact j)).high

theorem harmonic_exact (lo : 2^s ≤ n) (hi : n < 2^(s+1)) :
    Exact (harmonic n) (-(s:ℤ)) := by
  induction s generalizing n with
  | zero =>
    have eq : n=1 := by omega
    rw [eq,show harmonic 1=1 by norm_num [harmonic]]
    simpa using one_exact
  | succ r ih =>
    rw [pow_succ] at lo hi
    have sharp := ih (by omega : 2^r ≤ n/2) (by omega)
    have twice : Exact (2:ℚ) 1 := by simpa using exact_two 1
    have lead : Exact (harmonic (n/2)/2) (-(↑(r+1:ℕ):ℤ)) := by
      convert sharp.div twice using 1
      omega
    rw [halve_all]
    exact lead.add ((odds_whole _).of_le (by omega))

theorem harmonic_digits (lo : r ≤ s) (n : ℕ) :
    High (2^s*harmonic n - 2^r*harmonic (n/2^(s-r))) (↑(r+1:ℕ)) := by
  induction s,lo using Nat.le_induction generalizing n with
  | base => simp [High]
  | succ j ge ih =>
    have odd := (exact_two (j+1)).high.mul (odds_whole ((n+1)/2))
    convert (ih (n/2)).add (odd.of_le (by omega)) using 1
    rw [Nat.div_div_eq_div_mul,← pow_succ',show j-r+1=j+1-r by omega]
    conv_lhs => rw [halve_all]
    rw [pow_succ]
    ring

end Stripes.Binary
