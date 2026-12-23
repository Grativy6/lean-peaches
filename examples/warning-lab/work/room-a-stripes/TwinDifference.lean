import TwinOrders

namespace Stripes.Stride

variable {F G : ℕ → ℤ} {m c r i j u : ℕ} {a b : ℤ}

/-- Subtract two product recurrences before cancelling the index.
    The change of the old product is one digit too small to interfere. -/
theorem Law.next_change (left : Law m c a F) (right : Law m c b G)
    (step : OrderTwo u (a-b)) (deep : c*m ≤ u)
    (hi : j+1 < 2^m) (prior : (2:ℤ)^(u-c*m+1) ∣ F j-G j)
    (ord : OrderTwo r (↑(j+1:ℕ):ℤ)) :
    OrderTwo (u-c*r) ((F (j+1)-G (j+1))-(F j-G j)) := by
  obtain ⟨t,low,same⟩ := index_cost (Nat.succ_pos j) hi
  have small : r < m := lt_of_eq_of_lt (ord.unique same) low
  have le := (Nat.mul_le_mul_left c small.le).trans deep
  have exact0 := step.mul (left.stays (show j<2^m by omega))
  rw [Nat.add_zero] at exact0
  have rem : (2:ℤ)^(u+1) ∣ b*(F j-G j) := by
    have prod := mul_dvd_mul right.cost.lower prior
    rwa [← pow_add,show c*m+(u-c*m+1)=u+1 by omega] at prod
  have together := exact0.add rem
  apply (times_order ord c).cancel
  rw [Nat.add_sub_of_le le,Nat.cast_succ]
  convert together using 1
  linear_combination left.step j hi - right.step j hi

theorem Law.safe_change (left : Law m c a F) (right : Law m c b G)
    (step : OrderTwo u (a-b)) (deep : c*m ≤ u) (hi : i < 2^m) :
    (2:ℤ)^(u-c*m+1) ∣ F i-G i := by
  induction i with
  | zero => simp [left.unit,right.unit]
  | succ j ih =>
    have first := ih (by omega)
    obtain ⟨r,small,ord⟩ := index_cost (Nat.succ_pos j) hi
    have next := left.next_change right step deep hi first ord
    have le := Nat.mul_lt_mul_of_pos_left small left.pos
    have extra := dvd_trans (pow_dvd_pow _ (by omega : u-c*m+1 ≤ u-c*r)) next.lower
    exact (dvd_sub_left first).mp extra

theorem Law.delta (left : Law m c a F) (right : Law m c b G)
    (step : OrderTwo u (a-b)) (deep : c*m ≤ u)
    (lo : 0 < i) (hi : i < 2^m) (ord : OrderTwo r (i:ℤ)) :
    OrderTwo (u-c*r) ((F i-G i)-(F (i-1)-G (i-1))) := by
  cases i with
  | zero => omega
  | succ j =>
    exact left.next_change right step deep hi (left.safe_change right step deep (by omega)) ord

theorem Law.block (left : Law m c a F) (right : Law m c b G)
    (step : OrderTwo u (a-b)) (deep : c*m ≤ u)
    (peak : Crosses i j r) (bound : j < 2^m) :
    OrderTwo (u-c*r) ((F j-G j)-(F i-G i)) := by
  refine jump_sum (F:=fun d => F d-G d) peak ?_ ?_
  · intro x lo hi ord
    exact left.delta right step deep (by omega) (by omega) ord
  intro x lo hi miss
  obtain ⟨t,small,ord⟩ := index_cost (show 0 < x by omega) (by omega : x < 2^m)
  have below : t < r := by
    by_contra! bad
    exact miss (by exact_mod_cast dvd_trans (pow_dvd_pow (2:ℤ) bad) ord.lower)
  have := Nat.mul_lt_mul_of_pos_left below left.pos
  have := Nat.mul_lt_mul_of_pos_left small left.pos
  exact dvd_trans (pow_dvd_pow _ (by omega : u-c*r+1 ≤ u-c*t))
    (left.delta right step deep (by omega) (by omega) ord).lower

theorem Law.at_end (left : Law m c a F) (right : Law m c b G)
    (step : OrderTwo u (a-b)) (deep : c*m ≤ u)
    (pos : 0 < i) (hi : i < 2^m) :
    OrderTwo (u-c*i.log2) (F i-G i) := by
  simpa only [left.unit,right.unit,sub_self,sub_zero] using
    left.block right step deep (peak_zero pos) hi

end Stripes.Stride
