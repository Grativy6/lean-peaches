import TieChange
import TwinWeight

namespace Stripes.Stride

variable {m b j r x y e : ℕ}

def offset (m r : ℕ) := m-r+1
def input (m x : ℕ) := 2^m*(2*x+1)
def signal (m b j x : ℕ) := residual (input m x) b j

theorem input_order (m x : ℕ) : OrderTwo m (input m x:ℤ) := by
  rw [input,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact OrderTwo.scaled m (by omega)

theorem Tie.start (t : Tie m b j r) (x : ℕ) :
    (2:ℤ)^offset m r ∣ signal m b j x :=
  tied (input_order _ _) t.small t.hit t.pos t.same

theorem Tie.digit (t : Tie m b j r) (step : OrderTwo e ((x:ℤ)-y)) :
    OrderTwo (offset m r+e) (signal m b j x-signal m b j y) := by
  have change : OrderTwo (m+1+e) ((input m x:ℤ)-input m y) := by
    convert (OrderTwo.pow (m+1)).mul step using 1
    unfold input
    push_cast
    rw [pow_succ]
    ring
  have p := t.change (input_order _ _) (input_order _ _) change
  rwa [show m+1+e-r=offset m r+e by have := t.lt;unfold offset;omega] at p

theorem Tie.precision (t : Tie m b j r) (e x y : ℕ) :
    (2:ℤ)^(offset m r+e) ∣ signal m b j x-signal m b j y ↔ x%2^e=y%2^e := by
  by_cases same : x=y
  · simp [same]
  obtain ⟨v,ord⟩ := OrderTwo.exists_of_ne (show (x:ℤ)-y≠0 by omega)
  have exactAt := t.digit ord
  have divide : x%2^e=y%2^e ↔ (2:ℤ)^e ∣ (x:ℤ)-y := by
    rw [show (2:ℤ)^e=↑((2:ℕ)^e) by norm_cast,← Nat.modEq_iff_dvd]
    exact ⟨fun h => Eq.symm h,fun h => Eq.symm h⟩
  rw [divide]
  exact ⟨fun v => dvd_trans (pow_dvd_pow _ (by have := exactAt.le v;omega)) ord.lower,
    fun v => dvd_trans (pow_dvd_pow _ (by have := ord.le v;omega)) exactAt.lower⟩

theorem Tie.step (t : Tie m b j r) (e x : ℕ) :
    OrderTwo (offset m r+e) (signal m b j (x+2^e)-signal m b j x) := by
  exact t.digit (by rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_sub_cancel_left]
                    exact OrderTwo.pow e)

/-- Prescribing any e more output digits chooses one odd input
    word, written as 2*x+1 with x below 2^e. -/
theorem Tie.permutation (t : Tie m b j r) (target : ℤ)
    (base : (2:ℤ)^offset m r ∣ target) (e : ℕ) :
    ∃! x : ℕ, x < 2^e ∧ (2:ℤ)^(offset m r+e) ∣ signal m b j x-target := by
  have existsAt (u : ℕ) : ∃ x : ℕ, x < 2^u ∧
      (2:ℤ)^(offset m r+u) ∣ signal m b j x-target := by
    induction u with
    | zero => exact ⟨0,by decide,dvd_sub (t.start 0) base⟩
    | succ n ih =>
      obtain ⟨x,lo,div⟩ := ih
      rw [← Nat.add_assoc,pow_succ 2 n]
      by_cases full : (2:ℤ)^(offset m r+n+1) ∣ signal m b j x-target
      · exact ⟨x,by omega,full⟩
      have paid := equal_add (t.step n x) (show
        OrderTwo (offset m r+n) (signal m b j x-target) from ⟨div,full⟩)
      rw [sub_add_sub_cancel] at paid
      exact ⟨x+2^n,by omega,paid⟩
  obtain ⟨x,lo,div⟩ := existsAt e
  refine ⟨x,⟨lo,div⟩,?_⟩
  rintro y ⟨small,paid⟩
  have h := dvd_sub paid div
  rw [sub_sub_sub_cancel_right] at h
  have same := (t.precision e y x).mp h
  rwa [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt lo] at same

theorem Tie.all_orders (t : Tie m b j r) (e : ℕ) :
    ∃ x < 2^(e+1), OrderTwo (offset m r+e) (signal m b j x) := by
  obtain ⟨x,⟨low,div⟩,_⟩ := t.permutation 0 (dvd_zero _) e
  rw [sub_zero] at div
  rw [pow_succ]
  by_cases high : (2:ℤ)^(offset m r+e+1) ∣ signal m b j x
  · have shift := (t.step e x).add high
    rw [sub_add_cancel] at shift
    exact ⟨x+2^e,by omega,shift⟩
  exact ⟨x,by omega,div,high⟩

theorem Tie.correction (t : Tie m b j r) (e : ℕ) :
    ∃ N : ℕ, OrderTwo m (N:ℤ) ∧
      OrderTwo (m+(b+j+1)+(offset m r+e)) (Stride.correction N b (b+j+1)) := by
  obtain ⟨x,_,val⟩ := t.all_orders e
  refine ⟨_,input_order m x,transfer_error (input_order m x) (by omega) ?_⟩
  rw [show b+j+1-b-1=j by omega]
  exact val

end Stripes.Stride
