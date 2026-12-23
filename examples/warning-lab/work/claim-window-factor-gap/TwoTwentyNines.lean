import DialsAudit
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

def champion : ℕ := 2^6*3^4*5^2*7^2*11^1*13^1*17^1*19^1*23^1*29^1*31^1

theorem power_card {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p^a).divisors.card=a+1 := by rw [Nat.divisors_prime_pow hp,card_map,card_range]

theorem forty_thousand : champion=6064949221531200 ∧ champion.divisors.card=40320 := by
  refine ⟨by decide,?_⟩
  unfold champion
  rw [(show Nat.Coprime (2^6*3^4*5^2*7^2*11^1*13^1*17^1*19^1*23^1*29^1) (31^1) by decide).card_divisors_mul]
  rw [(show Nat.Coprime (2^6*3^4*5^2*7^2*11^1*13^1*17^1*19^1*23^1) (29^1) by decide).card_divisors_mul]
  rw [(show Nat.Coprime (2^6*3^4*5^2*7^2*11^1*13^1*17^1*19^1) (23^1) by decide).card_divisors_mul]
  rw [(show Nat.Coprime (2^6*3^4*5^2*7^2*11^1*13^1*17^1) (19^1) by decide).card_divisors_mul]
  rw [(show Nat.Coprime (2^6*3^4*5^2*7^2*11^1*13^1) (17^1) by decide).card_divisors_mul]
  rw [(show Nat.Coprime (2^6*3^4*5^2*7^2*11^1) (13^1) by decide).card_divisors_mul]
  rw [(show Nat.Coprime (2^6*3^4*5^2*7^2) (11^1) by decide).card_divisors_mul]
  rw [(show Nat.Coprime (2^6*3^4*5^2) (7^2) by decide).card_divisors_mul]
  rw [(show Nat.Coprime (2^6*3^4) (5^2) by decide).card_divisors_mul]
  rw [(show Nat.Coprime (2^6) (3^4) by decide).card_divisors_mul]
  rw [power_card (by decide : Nat.Prime 2) 6]
  rw [power_card (by decide : Nat.Prime 3) 4]
  rw [power_card (by decide : Nat.Prime 5) 2]
  rw [power_card (by decide : Nat.Prime 7) 2]
  rw [power_card (by decide : Nat.Prime 11) 1]
  rw [power_card (by decide : Nat.Prime 13) 1]
  rw [power_card (by decide : Nat.Prime 17) 1]
  rw [power_card (by decide : Nat.Prime 19) 1]
  rw [power_card (by decide : Nat.Prime 23) 1]
  rw [power_card (by decide : Nat.Prime 29) 1]
  rw [power_card (by decide : Nat.Prime 31) 1]

theorem best_integer (c : ℕ) :
    (∀ n : ℕ, n.divisors.card^5≤c^5*n) ↔ 29≤c := by
  constructor
  · intro all
    have h := all champion
    rw [forty_thousand.2,forty_thousand.1] at h
    by_contra! small
    have l := Nat.pow_le_pow_left (by omega : c≤28) 5
    omega
  exact fun le n => (tau_fifth n).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _))

theorem twenty_nine (L : ℕ) (other : L≠29) :
    L^20*2^29 < 29^20*2^L := by
  induction L with
  | zero => decide
  | succ L ih =>
    by_cases early : L<29
    · have small : ∀ x : Fin 30, x.val≠29 → x.val^20*2^29<29^20*2^x.val := by
        decide +kernel
      exact small ⟨L+1,by omega⟩ other
    have prev : L^20*2^29≤29^20*2^L := by
      rcases eq_or_ne L 29 with rfl|ne
      · exact le_rfl
      exact (ih ne).le
    have pay := Nat.pow_le_pow_left (by omega : 29*(L+1)≤30*L) 20
    rw [mul_pow,mul_pow] at pay
    have drop : (L+1)^20 < 2*L^20 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=29^20)
      rw [←mul_assoc]
      exact pay.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by omega) _))
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right drop (Nat.two_pow_pos 29))
    rw [mul_assoc,pow_succ' 2 L,mul_left_comm (29^20)]
    exact Nat.mul_le_mul_left _ prev

theorem best_log_integer (c : ℕ) :
    (∀ L : ℕ, 2*L^20≤c^20*2^L) ↔ 11≤c := by
  constructor
  · intro all
    have h := all 29
    by_contra! small
    have l := Nat.pow_le_pow_left (by omega : c≤10) 20
    omega
  exact fun le L => (single_log L).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _))

end Window.FactorGap
