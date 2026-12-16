import Window
import Mathlib.Data.Nat.Prime.Int

/-! One nonempty divisibility pattern in a Pascal row identifies the
prime that made it. The first return to a nonmultiple is a prime power. -/
namespace PrimeWorkshop.Frontier

variable {p q n i j h : ℕ}

theorem scaled (pp : p.Prime) (n i : ℕ) :
    ¬p ∣ n.choose (i*p) ↔ ¬p ∣ (n/p).choose i := by
  rw [lucas_step pp,Nat.mul_mod_left,Nat.mul_div_cancel _ pp.pos]
  simp

theorem transition (pp : p.Prime) {n j : ℕ} (pos : 0 < j)
    (prev : p ∣ n.choose (j-1)) (back : ¬p ∣ n.choose j) : p ∣ j := by
  have d : p ∣ j*n.choose j := by
    have e := Nat.choose_succ_right_eq n (j-1)
    rw [Nat.sub_add_cancel pos] at e
    rw [mul_comm,e]
    exact dvd_mul_of_dvd_left prev _
  exact (pp.dvd_mul.mp d).resolve_right back

/-- A run of nonmultiples, followed by a nonempty run of multiples,
followed by the first nonmultiple at j. -/
theorem prime_power_return (pp : p.Prime) (gap : h < j) (left : 0 < h)
    (early : ∀ i < j, (¬p ∣ n.choose i) ↔ i < h)
    (back : ¬p ∣ n.choose j) : ∃ a : ℕ, j = p^(a+1) := by
  induction j using Nat.strong_induction_on generalizing n h with
  | ind j ih =>
    have prev : p ∣ n.choose (j-1) := by
      by_contra e
      have := (early _ (by omega : j-1 < j)).mp e
      omega
    obtain ⟨k,rfl⟩ := transition pp (by omega) prev back
    rw [mul_comm p k] at early prev back gap ih ⊢
    have pos : 0 < k := by by_contra! h0;rw [show k=0 by omega,zero_mul] at gap;omega
    by_cases one : k = 1
    · exact ⟨0,by simp [one]⟩
    have dec : k < k*p := by simpa using Nat.mul_lt_mul_of_pos_left pp.one_lt pos
    have unit := (scaled pp _ _).mp back
    have backstep : h ≤ (k-1)*p := by
      by_contra! fail
      have lo : p-1 < h := by
        have := Nat.mul_le_mul_right p (show 1 ≤ k-1 by omega)
        omega
      have ha := ((lucas_step pp).mp ((early _ (by omega)).mpr lo)).1
      rw [Nat.mod_eq_of_lt (show p-1 < p by have := pp.pos;omega)] at ha
      have ok := (scaled pp _ _).mp ((early _ (by omega)).mpr fail)
      refine absurd prev ((lucas_step pp).mpr ?_)
      have e : k*p-1 = p-1+(k-1)*p := by
        have eq := Nat.sub_mul k 1 p
        rw [one_mul] at eq
        have := pp.pos
        omega
      rw [e,Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ pp.pos,
        Nat.mod_eq_of_lt (by have := pp.pos;omega : p-1 < p),
        Nat.div_eq_of_lt (by have := pp.pos;omega : p-1 < p),zero_add]
      exact ⟨ha,ok⟩
    let t := (h-1)/p+1
    have te (i : ℕ) : i < t ↔ i*p < h := by
      rw [show t = (h-1)/p+1 from rfl,Nat.lt_succ_iff,Nat.le_div_iff_mul_le pp.pos]
      omega
    have lt : t < k := by
      have : ¬k-1 < t := mt (te _).mp (not_lt_of_ge backstep)
      omega
    have next (i : ℕ) (a : i < k) : (¬p ∣ (n/p).choose i) ↔ i < t := by
      rw [←scaled pp,early _ (Nat.mul_lt_mul_of_pos_right a pp.pos),te]
    obtain ⟨a,e⟩ := ih k dec lt (Nat.zero_lt_succ _) next unit
    exact ⟨a+1,by rw [pow_succ _ (a+1),e]⟩

end PrimeWorkshop.Frontier
