import SevenBranch

/- A dyadic block average of the inverse squares of odd numbers.
   Only the first 64 terms are needed, independent of the width. -/
noncomputable section
namespace Stripes.Seven
open Center SquareTest Slide Finset

variable {n m t u a b : ℕ} {f g : ℕ → ℚ}

structure Smooth (f : ℕ → ℚ) : Prop where
  base : ∀ j, High (f j) 0
  step : ∀ {q d : ℕ}, 2^q ∣ d → ∀ j, High (f (d+j)-f j) ((q:ℤ)+1)

theorem Smooth.mul (x : Smooth f) (y : Smooth g) : Smooth fun j => f j*g j := by
  refine ⟨fun j => (x.base j).mul (y.base j),?_⟩
  intro q d div j
  have left := (x.step div j).mul (y.base (d+j))
  have right := (y.step div j).mul (x.base j)
  rw [add_zero] at left right
  convert left.add right using 1
  ring

theorem Smooth.summed (x : Smooth f) (cost : 2^m ∣ t) :
    High (∑ j ∈ range t, f j) m := by
  induction m generalizing t with
  | zero => exact High.sum fun j _ => x.base j
  | succ m ih =>
    rw [pow_succ'] at cost
    obtain ⟨d,hd⟩ := cost
    rw [mul_assoc] at hd
    let l := 2^m*d
    change t=2*l at hd
    have dv : 2^m ∣ l := dvd_mul_right _ _
    have step := High.sum (s:=range l) fun j _ => x.step dv j
    rw [sum_sub_distrib] at step
    have two : High (2*(∑ j ∈ range l, f j)) ((m:ℤ)+1) := by
      simpa only [pow_one,Nat.cast_one,add_comm] using (exact_two 1).high.mul (ih dv)
    rw [hd,two_mul,sum_range_add,Nat.cast_add,Nat.cast_one]
    convert two.add step using 1
    ring

theorem smooth_pair (n : ℕ) : Smooth fun j => 1/pair n j :=
  ⟨fun j => (one_exact.div (pair_exact n j)).high,fun div j => pair_move n j div⟩

theorem smooth_first (n : ℕ) : Smooth fun j => 1/denom (n+j) := by
  refine ⟨fun j => (one_exact.div (odds_exact _)).high,?_⟩
  intro q d div j
  have inc : High (-2*(d:ℚ)) ((q:ℤ)+1) := by
    simpa only [pow_one,Nat.cast_one,add_comm,neg_mul] using
      ((exact_two 1).high.mul (power_div div)).neg
  have diff : denom (n+j)-denom (n+(d+j))= -2*d := by unfold denom;push_cast;ring
  rw [one_div,one_div,inv_sub_inv (odds_exact _).ne (odds_exact _).ne,diff]
  exact (inc.div ((odds_exact _).mul (odds_exact _))).of_le (by omega)

theorem smooth_linear (n : ℕ) : Smooth fun j => denom j+n := by
  refine ⟨fun j => (odds_exact _).high.add (nat_high n),?_⟩
  intro q d div j
  have inc : High (2*(d:ℚ)) ((q:ℤ)+1) := by
    simpa only [pow_one,Nat.cast_one,add_comm] using (exact_two 1).high.mul (power_div div)
  convert inc using 1
  unfold denom
  push_cast
  ring

def inverses (t : ℕ) := ∑ j ∈ range t, 1/(denom j)^2

theorem join_squares (left : 2^a ∣ n) (right : 2^b ∣ t) :
    High (inverses (n+t)-inverses n-inverses t) ((a:ℤ)+b+2) := by
  have old : Smooth fun j => 1/denom j := by simpa using smooth_first 0
  have f := smooth_first n
  have cost := ((smooth_linear n).mul ((f.mul f).mul (old.mul old))).summed right
  have step := (((exact_two 2).high.mul (power_div left)).mul cost).neg
  rw [inverses,inverses,inverses,sum_range_add,add_sub_cancel_left,← sum_sub_distrib]
  convert step.of_le (by omega : (a:ℤ)+b+2 ≤ ↑(2:ℕ)+a+b) using 1
  rw [mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  have first := (odds_exact j).ne
  have last := (odds_exact (n+j)).ne
  field_simp
  unfold denom
  push_cast
  ring

set_option maxHeartbeats 1000000 in
theorem first_block : High (inverses 64-13*64) 13 := by
  have exact0 : inverses 64-13*64 =
      -9042069742831998168426166228437726324283891019803986944686621900452245379389214110836275974486541930255835136 /
        10883960067007474975976165702757666567757721200053738412748311209296280696270611336737260770574553226390625 := by
    norm_num [inverses,sum_range_succ,denom]
  have denomCost := exact_odd (by decide :
    Odd (10883960067007474975976165702757666567757721200053738412748311209296280696270611336737260770574553226390625:ℕ))
  have num := power_div (by decide :
    2^13 ∣ (9042069742831998168426166228437726324283891019803986944686621900452245379389214110836275974486541930255835136:ℕ))
  rw [exact0]
  simpa using num.neg.div denomCost

theorem average_power (large : 6 ≤ m) :
    High (inverses (2^m)-13*((2^m:ℕ):ℚ)) ((m:ℤ)+7) := by
  induction m,large using Nat.le_induction with
  | base => simpa using first_block
  | succ m ge ih =>
    have join := join_squares (dvd_refl (2^m)) (dvd_refl (2^m))
    have double := (exact_two 1).high.mul ih
    rw [pow_succ,mul_two]
    convert (join.of_le (by omega : (↑(m+1:ℕ):ℤ)+7 ≤ ↑m+m+2)).add
      (double.of_le (by omega)) using 1
    push_cast
    ring

theorem average (large : 6 ≤ m) (cost : 2^m ∣ n) :
    High (inverses n-13*(n:ℚ)) ((m:ℤ)+7) := by
  obtain ⟨d,rfl⟩ := cost
  induction d with
  | zero => simp [inverses,High]
  | succ d ih =>
    have step := join_squares (dvd_mul_right (2^m) d) (dvd_refl (2^m))
    rw [Nat.mul_succ]
    convert ((step.of_le (by omega : (m:ℤ)+7 ≤ m+m+2)).add ih).add
      (average_power large) using 1
    push_cast
    ring

theorem odd_lead (large : 6 ≤ m) (cost : 2^m ∣ n) :
    High (odds n+13*(n:ℚ)^2) (2*(m:ℤ)+7) := by
  have old : Smooth fun j => 1/denom j := by simpa using smooth_first 0
  have move := ((smooth_pair n).mul old).summed cost
  have step := ((exact_two 1).high.mul (power_div cost)).mul move
  have eq : High ((∑ j ∈ range n, 1/pair n j)+inverses n) ((m:ℤ)+7) := by
    convert step.of_le (by omega : (m:ℤ)+7 ≤ ↑(1:ℕ)+m+m) using 1
    rw [inverses,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro j _
    have first := (odds_exact j).ne
    have last := (other_exact n j).ne
    rw [pair]
    field_simp
    ring
  have reduced := eq.sub (average (by omega) cost)
  rw [odds_pair]
  convert ((power_div cost).mul reduced).of_le (by omega :
    2*(m:ℤ)+7 ≤ m+(m+7)) using 1
  ring

end Stripes.Seven
