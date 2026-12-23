import CrossingIndex

namespace Stripes.Stride

def plus (N j : ℕ) : ℤ := (N+j).choose j
def minus (N j : ℕ) : ℤ := (-1)^j*((N-1).choose j:ℤ)
def twin (N j : ℕ) := plus N j*minus N j

variable {N i j m r p c : ℕ} {d : ℤ} {F : ℕ → ℤ}

structure Law (m c : ℕ) (d : ℤ) (F : ℕ → ℤ) : Prop where
  unit : F 0=1
  pos : 1 ≤ c
  cost : OrderTwo (c*m) d
  step : ∀ j : ℕ, j+1 < 2^m →
    ((j:ℤ)+1)^c*(F (j+1)-F j)=d*F j

theorem plus_step (N j : ℕ) :
    ((j:ℤ)+1)*plus N (j+1)=((j:ℤ)+1+N)*plus N j := by
  have eq := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (N+j) j)
  rw [plus,plus,← Nat.add_assoc]
  push_cast at eq
  linear_combination -eq

theorem minus_step (positive : 0 < N) (low : j < N) :
    ((j:ℤ)+1)*minus N (j+1)=((j:ℤ)+1-N)*minus N j := by
  have eq := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq (N-1) j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : j ≤ N-1),
    Nat.cast_sub positive,Nat.cast_succ,Nat.cast_one] at eq
  rw [minus,minus,pow_succ]
  linear_combination -(-1:ℤ)^j*eq

theorem input_ge (h : OrderTwo m (N:ℤ)) : 2^m ≤ N := by
  have pos : 0 < N := Nat.pos_of_ne_zero (by exact_mod_cast h.ne_zero)
  exact Nat.le_of_dvd pos (by exact_mod_cast h.lower)

theorem plus_law (h : OrderTwo m (N:ℤ)) : Law m 1 (N:ℤ) (plus N) := by
  refine ⟨by simp [plus],by decide,by simpa using h,?_⟩
  intro j _
  rw [pow_one]
  linear_combination plus_step N j

theorem minus_law (h : OrderTwo m (N:ℤ)) : Law m 1 (-(N:ℤ)) (minus N) := by
  refine ⟨by simp [minus],by decide,by simpa using h.neg,?_⟩
  intro j hj
  have := input_ge h
  rw [pow_one]
  linear_combination minus_step (N:=N) (j:=j) (by omega) (by omega)

theorem twin_law (h : OrderTwo m (N:ℤ)) : Law m 2 (-((N:ℤ)^2)) (twin N) := by
  refine ⟨by simp [twin,plus,minus],by decide,by simpa only [sq,two_mul] using (h.mul h).neg,?_⟩
  intro j hj
  have := input_ge h
  have a := plus_step N j
  have b := minus_step (N:=N) (j:=j) (by omega) (by omega)
  have eq := congrArg₂ (· * ·) a b
  rw [twin,twin]
  linear_combination eq

theorem times_order (ord : OrderTwo r d) (c : ℕ) :
    OrderTwo (c*r) (d^c) := by
  induction c with
  | zero => simpa using OrderTwo.pow 0
  | succ c ih => rw [Nat.succ_mul,pow_succ];exact ih.mul ord

theorem index_cost (lo : 0 < i) (hi : i < 2^m) :
    ∃ r < m, OrderTwo r (i:ℤ) := by
  obtain ⟨r,ord⟩ := OrderTwo.exists_of_ne (show (i:ℤ)≠0 by omega)
  have le : 2^r ≤ i := Nat.le_of_dvd lo (by exact_mod_cast ord.lower)
  exact ⟨r,(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (le.trans_lt hi),ord⟩

theorem Law.move (rule : Law m c d F) (hi : j+1 < 2^m)
    (prior : OrderTwo 0 (F j)) (order : OrderTwo r (↑(j+1:ℕ):ℤ)) :
    OrderTwo (c*(m-r)) (F (j+1)-F j) := by
  obtain ⟨u,low,same⟩ := index_cost (Nat.succ_pos j) hi
  have le : r ≤ m := (order.unique same).le.trans low.le
  have step := rule.step j hi
  have next := rule.cost.mul prior
  rw [Nat.add_zero,← step,← Nat.cast_succ] at next
  apply (times_order order c).cancel
  rwa [← Nat.left_distrib,Nat.add_sub_of_le le]

theorem Law.stays (rule : Law m c d F) (hi : j < 2^m) :
    OrderTwo 0 (F j) := by
  induction j with
  | zero => rw [rule.unit];exact OrderTwo.unit (by decide)
  | succ j ih =>
    obtain ⟨r,small,ord⟩ := index_cost (Nat.succ_pos j) hi
    have first := ih (by omega)
    have next := rule.move hi first ord
    have le : 1 ≤ c*(m-r) := Nat.mul_pos rule.pos (by omega)
    have gain := first.add (dvd_trans (pow_dvd_pow _ le) next.lower)
    rwa [add_sub_cancel] at gain

theorem Law.difference (rule : Law m c d F) (low : 0 < i)
    (hi : i < 2^m) (order : OrderTwo r (i:ℤ)) :
    OrderTwo (c*(m-r)) (F i-F (i-1)) := by
  cases i with
  | zero => omega
  | succ j => exact rule.move hi (rule.stays (by omega)) order

theorem Law.interval (rule : Law m c d F)
    (peak : Crosses i j r) (bound : j < 2^m) :
    OrderTwo (c*(m-r)) (F j-F i) := by
  refine jump_sum peak ?_ ?_
  · intro a lo hi ord
    exact rule.difference (by omega) (by omega) ord
  intro a lo hi miss
  obtain ⟨t,small,ord⟩ := index_cost (show 0 < a by omega) (by omega : a < 2^m)
  have below : t < r := by
    by_contra! bad
    exact miss (by exact_mod_cast dvd_trans (pow_dvd_pow (2:ℤ) bad) ord.lower)
  have strict : c*(m-r) < c*(m-t) :=
    Nat.mul_lt_mul_of_pos_left (by omega) rule.pos
  exact dvd_trans (pow_dvd_pow _ strict) (rule.difference (by omega) (by omega) ord).lower

end Stripes.Stride
