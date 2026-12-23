import FixedModel

noncomputable section
namespace Stripes.Fixed
open Center Polynomial SquareTest Finset

variable {i b S n σ v R j U : ℕ} {e f g : ℚ} {P : ℚ[X]}

def term (P : ℚ[X]) (i σ n j : ℕ) : ℚ[X] :=
  if j=i then weightPoly P j else pole n (offset i σ j) (weightPoly P j)

def test (P : ℚ[X]) (i σ n U : ℕ) : ℚ[X] :=
  cut n (∑ j ∈ range (U+1), term P i σ n j)

theorem test_degree (P : ℚ[X]) (i σ n U : ℕ) : (test P i σ n U).natDegree ≤ n :=
  cut_degree _ _

theorem normal_term (ok : Room i σ v R) (cost : Costs P 0 0)
    (other : j≠chosen i R) :
    High ((term P i σ (degreeAt R) j).coeff (degreeAt R)) (barrier i R σ) := by
  have live := poly_int cost j
  have low := (barrier_negative ok).le
  rw [term]
  split
  · exact (live.unit _).of_le low
  rename_i apart
  obtain ⟨d,_,price⟩ := natural_difference apart
  have step : Exact (offset i σ j) ((d:ℤ)-σ) := price.div (exact_two σ)
  by_cases slim : d ≤ σ
  · exact ((pole_cost live step (by omega : (d:ℤ)-σ ≤ 0) _).unit _).of_le low
  have pay := Moments.high_int.mp (show High (((j:ℤ)-i:ℤ):ℚ) d by simpa using price.high)
  have gap := order_gap ok (by omega) pay apart other
  have heavy := at_unit_ball cost (step.high.of_le (by omega)) j
  exact (principal_lower live step (by omega) heavy _).of_le (le_min low gap)

theorem chosen_term (ok : Room i σ v R) (curve : Curve e f g v)
    (left : b < i) (small : S ≤ 2^i) :
    ∃ r < barrier i R σ,
      Exact ((term (model b S i σ e f g (degreeAt R)) i σ (degreeAt R)
        (chosen i R)).coeff (degreeAt R)) r := by
  have old := ok.old
  have big := ok.big
  have room := ok.space
  have order : (offset i σ (chosen i R))=(2:ℚ)^(R+2-σ) := special_value ok
  have step : Exact (offset i σ (chosen i R)) ((↑(R+2:ℕ):ℤ)-σ) := by
    rw [order,← Nat.cast_sub (by omega : σ ≤ R+2)]
    exact exact_two _
  have lo : b+S*2^(R+2-i) < chosen i R := by
    have h := Nat.mul_le_mul_right (2^(R+2-i)) small
    rw [← pow_add,Nat.add_sub_of_le (by omega : i ≤ R+2)] at h
    unfold chosen
    omega
  have wide : chosen i R < 2^(R+2+1) := by
    have inc := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : R ≤ R+2)
    rw [chosen,pow_succ (2:ℕ) (R+2)]
    omega
  obtain ⟨r,limit,exactR⟩ := weight_near lo wide (at_special ok curve b S) (by omega)
  have win : r-(degreeAt R:ℤ)*((↑(R+2:ℕ):ℤ)-σ) < barrier i R σ := by
    unfold barrier score
    unfold chosen at limit
    omega
  have neg := win.trans (barrier_negative ok)
  rw [term,ite_eq_right (by unfold chosen;have := Nat.two_pow_pos (R+2);omega : chosen i R≠i)]
  exact ⟨_,win,principal_exact (poly_int (model_cost curve _ _ _ _ _) _) step
    (by omega) exactR (by omega)⟩

/-- All large cuts have a nonintegral coefficient at the same degree. -/
theorem leading (ok : Room i σ v R) (curve : Curve e f g v)
    (left : b < i) (small : S ≤ 2^i) (long : chosen i R ≤ U) :
    ¬ High ((test (model b S i σ e f g (degreeAt R)) i σ (degreeAt R) U).coeff
      (degreeAt R)) 0 := by
  let p := model b S i σ e f g (degreeAt R)
  let n := degreeAt R
  obtain ⟨r,low,chosenCost⟩ := chosen_term ok curve left small
  intro bad
  rw [test,cut_top,finsetSum_coeff,← add_sum_erase _ _ (mem_range_succ_iff.mpr long)] at bad
  have others : High (∑ j ∈ (range (U+1)).erase (chosen i R), (term p i σ n j).coeff n)
      (barrier i R σ) := High.sum fun j hj =>
        normal_term ok (model_cost curve _ _ _ _ _) (mem_erase.mp hj).1
  have win := chosenCost.add (others.of_le (by omega : r+1 ≤ barrier i R σ))
  exact (barrier_negative ok).not_ge ((win.le bad).trans low.le)

end Stripes.Fixed
