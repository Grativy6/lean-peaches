import ForcedTurn
import GapRoom

noncomputable section
namespace Stripes.Center
open Finset

variable {a A b k q m D n i : ℕ} {C γ p : ℤ}

/-- If the bottom n bits already dominate A, then subtraction of
    A has no borrow at n or above. -/
theorem borrow_word (lo : A ≤ k) (pos : 0 < n)
    (paid : n ≤ (k.choose A).factorization 2) : k%2^n < A := by
  by_contra! big
  rw [Nat.factorization_choose Nat.prime_two lo (Nat.lt_succ_self _)] at paid
  have sub : ((Ico 1 (Nat.log 2 k+1)).filter (fun t =>
      2^t ≤ A%2^t+(k-A)%2^t)) ⊆ Ico 1 n := by
    intro t ht
    obtain ⟨mem,borrow⟩ := mem_filter.mp ht
    refine mem_Ico.mpr ⟨(mem_Ico.mp mem).1,?_⟩
    by_contra! high
    have le := Nat.mod_le (k%2^t) (2^n)
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 high)] at le
    have ok := big.trans le
    have upper := Nat.mod_lt k (Nat.two_pow_pos t)
    have eq : k ≡ k%2^t [MOD 2^t] := by simp [Nat.ModEq]
    have diff := Nat.ModEq.sub_right lo ok eq
    unfold Nat.ModEq at diff
    rw [Nat.mod_eq_of_lt (by omega : k%2^t-A<2^t)] at diff
    rw [diff,Nat.mod_eq_of_lt (by omega : A<2^t)] at borrow
    omega
  have h := paid.trans (card_le_card sub)
  rw [Nat.card_Ico] at h
  omega

theorem forced_weight (g : Gap a A q m D) (le : a ≤ k)
    (quadratic : High (moment a k 2) (-(2*(m:ℤ)))) :
    2*q ≤ A+(k.choose A).factorization 2+2*m := by
  have old := g.above.le.trans le
  have mem : A ∈ (range (k+1)).erase a :=
    mem_erase.mpr ⟨g.above.ne,mem_range_succ_iff.mpr old⟩
  rw [moment,← sum_erase_add _ _ mem] at quadratic
  have tail : High (∑ j ∈ ((range (k+1)).erase a).erase A,
      (w k j:ℚ)/((a:ℚ)-j)^2) (-(2*(m:ℤ))) := by
    apply High.sum
    intro j hj
    obtain ⟨diff,rest⟩ := mem_erase.mp hj
    obtain ⟨out,lo⟩ := mem_erase.mp rest
    exact (other_moments g (mem_range_succ_iff.mp lo) diff out).1
  have h := quadratic.sub tail
  rw [add_sub_cancel_left] at h
  have := ((weight old).div g.shift.sq).le h
  omega

theorem High.div {x y : ℚ} {l : ℤ} (h : High x p) (other : Exact y l) :
    High (x/y) (p-l) := by
  have inv : Exact y⁻¹ (-l) := ⟨inv_ne_zero other.ne,by rw [padicValRat.inv,other.eq]⟩
  simpa only [div_eq_mul_inv,sub_eq_add_neg] using h.mul inv.high

theorem weight_diff (le : b ≤ k) (dv : 2^n ∣ k-b) (j : ℕ) :
    High ((w k j:ℚ)-(w b j:ℚ)) (((n+j-Nat.log 2 j:ℕ):ℤ)) := by
  have h := weight_change b (k-b) n j dv
  rw [Nat.sub_add_cancel le] at h
  have high := (padicValInt_dvd_iff (p:=2) (n+j-Nat.log 2 j) _).mp (by simpa using h)
  rw [← Int.cast_sub,High,padicValRat.of_int]
  rcases high with z|hi
  · exact Or.inl (by rw [z];simp)
  · exact Or.inr (by exact_mod_cast hi)

/-- Lower bound on the order of a change when both the pole address
    and the allowance are moved. -/
theorem move_term (g : Gap a A q m D) (earlier : b < A) (le : a ≤ k)
    (dv : 2^n ∣ k-b) (cost : p ≤ (n:ℤ)-m) (depth : p ≤ (q:ℤ)-2*m)
    (j : ℕ) (out : j ≠ a) (away : j ≠ A) :
    High ((w k j:ℚ)/((a:ℚ)-j) - (w b j:ℚ)/((A:ℚ)-j)) p := by
  obtain ⟨t,price,_,bound⟩ := other_price g away out
  have move := (weight_diff (by have := g.above; omega : b ≤ k) dv j).div price
  have enough : p ≤ ((n+j-Nat.log 2 j:ℕ):ℤ)-t := by
    have := Nat.log_le_self 2 j
    have := Lift.log_bound (i:=j)
    have pos := g.pos
    by_cases z : j=0
    · subst j
      simp at *
      omega
    have twice := this (by omega)
    omega
  rw [show (w k j:ℚ)/((a:ℚ)-j)-(w b j:ℚ)/((A:ℚ)-j) =
      ((w k j:ℚ)-(w b j:ℚ))/((a:ℚ)-j)+
      ((w b j:ℚ)/((a:ℚ)-j)-(w b j:ℚ)/((A:ℚ)-j)) by rw [sub_div];ring]
  apply (move.of_le enough).add
  by_cases low : j ≤ b
  · obtain ⟨s,small,old⟩ := natural_difference away.symm
    rw [max_eq_left (by omega : j ≤ A)] at small
    have lt := Nat.log_lt_of_lt_pow (by omega : A ≠ 0) g.cut
    have temp := old.add (g.shift.high.of_le (by have := g.early;omega))
    rw [add_comm,sub_add_sub_cancel] at temp
    have dt := price.unique temp
    have h := (((weight low).mul g.shift).div (price.mul old)).high.neg
    rw [show (w b j:ℚ)/((a:ℚ)-j)-(w b j:ℚ)/((A:ℚ)-j) =
        -((w b j:ℚ)*((a:ℚ)-A)/(((a:ℚ)-j)*((A:ℚ)-j))) by
        field_simp [price.ne,old.ne]; ring]
    exact h.of_le (by omega)
  · simp [High,w,Nat.choose_eq_zero_of_lt (by omega : b<j)]

end Stripes.Center
