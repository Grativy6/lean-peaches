import OldClasses
import SecondChange

noncomputable section
namespace Stripes.Slide
open Center Moments Finset Polynomial

variable {b a k t m J r e y j h : ℕ}

theorem int_high (i : ℤ) : High (i:ℚ) 0 :=
  (high_int (h:=0)).mpr (by simp)

theorem mul_int {x : ℚ} {p : ℤ} (hit : High x p) (i : ℤ) : High ((i:ℚ)*x) p := by
  simpa only [zero_add] using (int_high i).mul hit

theorem clear_cost (safe : Clear a J e) (small : j ≤ J) :
    ∃ u ≤ e, Exact ((a:ℚ)-j) u := by
  have cap := safe j small
  obtain ⟨u,price⟩ := OrderTwo.exists_of_ne (show (a:ℤ)-j≠0 by intro eq;simp [eq] at cap)
  refine ⟨u,by by_contra! bad;exact cap (dvd_trans (pow_dvd_pow _ bad) price.lower),?_⟩
  simpa using Run.of_order price

def increase (b m t j : ℕ) := (w (row b m t) j:ℚ)-w b j

theorem inc_high (b m t j : ℕ) : High (increase b m t j) m := by
  apply (weight_diff (show b ≤ row b m t from Nat.le_add_right _ _)
    (by simp [row] : 2^m ∣ row b m t-b) j).of_le
  have := Nat.log_le_self 2 j
  omega

theorem inc_linear (b m t j : ℕ) :
    High (increase b m t j - t*increase b m 1 j) (2*(m:ℤ)) := by
  let g (x : ℕ) := increase b m x j-(x:ℚ)*increase b m 1 j
  have slope (x : ℕ) : High ((g (x+2)-g (x+1))-(g (x+1)-g x)) (2*(m:ℤ)) := by
    have step := high_int.mpr (Parity.second_weight (dvd_refl (2^m)) j (row b m x))
    rw [Int.cast_sub,Int.cast_sub,Int.cast_sub] at step
    have low : 2*Nat.log 2 j ≤ j := by
      by_cases z : j=0
      · simp [z]
      exact (Nat.mul_le_pow (by decide : 2 ≠ 1) _).trans (Nat.pow_log_le_self 2 z)
    have move : row b m (x+1)=2^m+row b m x := by unfold row;ring
    have move' : row b m (x+2)=2^m+(2^m+row b m x) := by unfold row;ring
    convert step.of_le (show 2*(m:ℤ) ≤ ↑(2*m+j-2*Nat.log 2 j:ℕ) by omega) using 1
    simp only [g,increase,move,move']
    push_cast
    ring
  have all (n : ℕ) : High (g n) (2*(m:ℤ)) ∧ High (g (n+1)) (2*(m:ℤ)) := by
    induction n with
    | zero => simp [g,High,increase,row]
    | succ i ih =>
      have move := (slope i).add (ih.2.sub ih.1)
      rw [sub_add_cancel] at move
      exact ⟨ih.2,by simpa using move.add ih.2⟩
  exact (all t).1

def shift (b m t a J : ℕ) := ∑ i ∈ range (J+1), increase b m t i/((a:ℚ)-i)

theorem shift_cost (safe : Clear a J e) (b m t : ℕ) :
    High (shift b m t a J) ((m:ℤ)-e) := by
  apply High.sum
  intro i hi
  obtain ⟨u,cap,ord⟩ := clear_cost safe (mem_range_succ_iff.mp hi)
  exact ((inc_high _ _ _ _).div ord).of_le (by omega)

theorem shift_linear (b t : ℕ) (safe : Clear a J e) (next : Clear y J e)
    (near : (2:ℤ)^r ∣ (a:ℤ)-y) (le : r ≤ m) :
    High (shift b m t a J - t*shift b m 1 y J) ((m:ℤ)+r-2*e) := by
  unfold shift
  rw [mul_sum,← sum_sub_distrib]
  apply High.sum
  intro i hi
  obtain ⟨u,cap,p⟩ := clear_cost safe (mem_range_succ_iff.mp hi)
  obtain ⟨v,limit,q⟩ := clear_cost next (mem_range_succ_iff.mp hi)
  have high := high_int.mpr near
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at high
  have term := mul_int (inc_high b m 1 i) t
  rw [Int.cast_natCast] at term
  have one := (inc_linear b m t i).div p
  have two := (term.mul high).div (p.mul q)
  convert (one.of_le (by omega : (m:ℤ)+r-2*e ≤ 2*(m:ℤ)-u)).sub
    (two.of_le (by omega)) using 1
  have pn := p.ne
  have qn := q.ne
  field_simp
  ring

end Stripes.Slide
