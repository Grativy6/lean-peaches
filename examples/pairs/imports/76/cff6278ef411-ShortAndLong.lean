import StartEarlier

namespace Earlier
open Window.FactorGap Window.Beyond Window.Warning Window.Center

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

def broad := 58905625000000

/-- Combine two upper bounds on squares without approximating a square root. -/
theorem add_cost {x y r s n : ℕ} (u : x^2≤r^2*n) (v : y^2≤s^2*n)
    (pr : 0<r) (ps : 0<s) : (x+y)^2≤(r+s)^2*n := by
  have a := Nat.mul_le_mul_left (s*(r+s)) u
  have b := Nat.mul_le_mul_left (r*(r+s)) v
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pr ps)
  nlinarith only [a,b,two_mul_le_add_sq (s*x) (r*y)]

theorem short_estimate {n k u : ℕ} (tiny : 16≤n) (limit : n<2^511)
    (fee : k≤3*u^2+42*((n.log2+1)*(n.sqrt+1))) (slope : u^4≤1595^4*n) :
    k^2<broad*n := by
  have len : n.log2+1≤511 := (Nat.log2_lt (by omega : n≠0)).mpr limit
  have a : (3*u^2)^2 ≤ 7632075^2*n := by nlinarith only [slope]
  have root : (n.sqrt+1)^2 ≤ 4*n := by rw [pow_two];exact (use_scale n tiny).near
  have b : (42*((n.log2+1)*(n.sqrt+1)))^2 ≤ 42924^2*n := by
    rw [mul_pow,mul_pow]
    have h := Nat.mul_le_mul_left (42^2) (Nat.mul_le_mul (Nat.pow_le_pow_left len 2) root)
    exact h.trans_eq (by ring)
  exact lt_of_le_of_lt ((Nat.pow_le_pow_left fee 2).trans
      (add_cost a b (by decide) (by decide)))
    (Nat.mul_lt_mul_of_pos_right (by decide : (7632075+42924)^2 < broad) (by omega))

theorem earlier {n k : ℕ} (pos : 0<k) (hit : Extra n k) (late : n≠2*k+1) :
    3*(k+1)<n ∧ k^2<broad*n := by
  have past := (after_halfway k n pos hit).resolve_left late
  refine ⟨past,?_⟩
  by_cases big : 2^511≤n
  · exact (improved pos hit late big).trans_le (Nat.mul_le_mul_right _ (by decide))
  by_cases small : k<20
  · have u := Nat.pow_le_pow_left (by omega : k≤19) 2
    unfold broad;omega
  obtain ⟨_,b,count⟩ := (power_iff n k).mp hit
  have ok := Later.of_power (by omega : 16≤k) (by omega : 3*k<n) count
  have sc := use_scale n (by omega)
  obtain ⟨T,ct,tau⟩ := available n
  exact short_estimate (by omega) (by omega) (sc.short ok (by omega) tau) (short_budget sc ct)

theorem new_gate {n k : ℕ} (pos : 0<k) (hit : Extra n k) (late : n≠2*k+1)
    (big : 2^511≤n ∨ ticket broad 512≤k) : k^2<144*n := by
  apply improved pos hit late
  rcases big with long|wide
  · exact long
  have seen := (exactly (by decide : 2≤512) (by decide : 0<broad) k).mpr
    wide n (earlier pos hit late).2
  exact (Nat.le_log2 (by have := (earlier pos hit late).1;omega : n≠0)).mp (by omega)

end Earlier
