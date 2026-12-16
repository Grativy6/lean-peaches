import Strips

namespace PrimeWorkshop.Frontier

theorem oneDigit {n k p : ℕ} (prime : p.Prime) (lt : n < p) :
    ¬ p ∣ n.choose k ↔ k ≤ n := by
  constructor
  · exact fun h => le_of_not_gt fun bad => h (by simp [Nat.choose_eq_zero_of_lt bad])
  intro le dvd
  exact lt.not_ge (prime.dvd_factorial.mp (show p ∣ n.factorial by
    rw [←Nat.choose_mul_factorial_mul_factorial le]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd _) _))

theorem bitOne (i : ℕ) : (1:ℕ).testBit i = true ↔ i = 0 := by
  rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]

theorem strip_iff {p n : ℕ} (prime : p.Prime) (w f i scale : ℕ)
    (small : n < 2^f) (wide : n+1 < 2^w) :
    (strip p w f n scale).testBit i = true ↔
       ∃ k, ¬p ∣ n.choose k ∧ i = scale*k := by
  induction f generalizing n i scale with
  | zero =>
    have : n=0 := by simpa using small
    rw [this,strip]
    simp only [oneDigit prime prime.pos,bitOne,Nat.le_zero,exists_eq_left,mul_zero]
  | succ f ih =>
    rw [strip]
    by_cases h : n < p
    · rw [ite_eq_left h,copies_iff _ _ _ _ _ wide]
      simp only [oneDigit prime h,bitOne,Nat.lt_succ_iff]
      constructor
      · rintro ⟨j,le,b,eq,rfl⟩
        exact ⟨j,le,by omega⟩
      rintro ⟨j,hj,rfl⟩
      exact ⟨j,hj,0,by simp,by simp⟩
    have pm := Nat.mod_lt n prime.pos
    have hm : n%p ≤ n := Nat.mod_le ..
    have div : n/p < 2^f := by
      rw [Nat.div_lt_iff_lt_mul prime.pos]
      exact small.trans_le (by rw [pow_succ];exact Nat.mul_le_mul_left _ prime.two_le)
    have le := Nat.div_le_self n p
    rw [ite_eq_right h,copies_iff _ _ _ _ _ (by omega)]
    constructor
    · rintro ⟨j,hj,b,hb,hi⟩
      obtain ⟨k,ok,rfl⟩ := (ih _ _ div (by omega)).mp hb
      have sm : j < p := by omega
      refine ⟨j+p*k,(lucas_step prime).mpr ?_,by rw [mul_add,←mul_assoc];exact hi⟩
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm,Nat.add_mul_div_left _ _ prime.pos,
        Nat.div_eq_of_lt sm,zero_add]
      exact ⟨by omega,ok⟩
    rintro ⟨j,hj,rfl⟩
    obtain ⟨lo,good⟩ := (lucas_step prime).mp hj
    refine ⟨j%p,by omega,scale*p*(j/p),(ih _ _ div (by omega)).mpr ⟨_,good,rfl⟩,?_⟩
    rw [mul_assoc scale p,←mul_add,Nat.mod_add_div]

def marked (n p : ℕ) := strip p 10 10 n 1

theorem marked_iff {p n : ℕ} (small : n ≤ 820) (prime : p.Prime) (i : ℕ) :
    (marked n p).testBit i = true ↔ ¬p ∣ n.choose i := by
  rw [marked,strip_iff prime _ _ _ _ (by omega) (by omega)]
  simp

end PrimeWorkshop.Frontier
