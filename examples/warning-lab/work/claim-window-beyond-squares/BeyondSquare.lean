import Escape
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

open Filter
variable {k n b h q L A H t : ℕ}

/-- An explicit, deliberately generous threshold for an arbitrary scale. -/
def threshold (A : ℕ) := 2^height A

theorem high_width (pos : 0<A) (big : threshold A≤k) (ok : Later k n b) :
    (A*k)^2≤n := by
  have lot : height A≤k := (Nat.lt_pow_self (by decide : 1<2)).le.trans big
  have past := ok.past
  have plenty : 2^height A < 2^(n.log2+1) :=
    lt_trans (lt_of_le_of_lt big (by omega : k<n)) Nat.lt_log2_self
  exact high_row pos lot ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp plenty).le ok

theorem escape_square (pos : 0<A) (big : threshold A≤k)
    (hit : Extra n k) (later : n≠2*k+1) : (A*k)^2≤n := by
  have lot : height A≤k := (Nat.lt_pow_self (by decide : 1<2)).le.trans big
  have wide := (enough pos lot).2.1
  have kpos : 0<k := by omega
  have size := (after_halfway k n kpos hit).resolve_left later
  obtain ⟨_,b,e⟩ := (power_iff n k).mp hit
  exact high_width pos big (Later.of_power (by omega) (by omega) e)

theorem every_multiple (t : ℕ) (big : threshold (t+1) ≤ k)
    (hit : Extra n k) (later : n≠2*k+1) : t*k^2<n := by
  have pos : 0<k := (Nat.two_pow_pos _).trans_le big
  have u := escape_square (Nat.succ_pos t) big hit later
  rw [mul_pow] at u
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (by nlinarith : t<(t+1)^2) (by positivity)) u

theorem large_limit (t k n : ℕ) (big : threshold (t+1)≤k) (le : n≤t*k^2) :
    Extra n k ↔ n=2*k+1 := by
  constructor
  · intro hit
    by_contra bad
    exact le.not_gt (every_multiple t big hit bad)
  rintro rfl
  exact halfway _

theorem binomial (t k n : ℕ) (big : threshold (t+1)≤k) (le : n≤t*k^2) :
    (∃ b : ℕ,(∑ j∈range (k+1),n.choose j)=2^b) ↔ n≤k ∨ n=2*k+1 := by
  rw [←standard_count]
  by_cases low : n≤k
  · exact iff_of_true ⟨n,saturated _ _ low⟩ (Or.inl low)
  rw [←large_limit _ _ _ big le,power_iff,and_iff_right (by omega : k<n),or_iff_right low]

theorem beyond (t : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ n≤t*k^2, (Extra n k ↔ n=2*k+1) :=
  eventually_atTop.2 ⟨threshold (t+1),fun k big n le => large_limit _ k n big le⟩

theorem finite_exceptions (t : ℕ) :
    {p : ℕ × ℕ | p.2≤t*p.1^2 ∧ Extra p.2 p.1 ∧ p.2≠2*p.1+1}.Finite := by
  let K := threshold (t+1)
  apply ((Set.finite_Iic K).prod (Set.finite_Iic (t*K^2))).subset
  rintro ⟨k,n⟩ ⟨le,hit,late⟩
  have small : k≤K := by
    by_contra! large
    exact (show n≤t*k^2 from le).not_gt (every_multiple t large.le hit late)
  exact ⟨small,le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _))⟩

theorem one_objection (pos : 0<A) (big : threshold A≤k) (past : 3*k<n)
    (small : n<(A*k)^2) (room : b+n/k<n) :
    ∃ p : ℕ, p.Prime ∧ k<p ∧ p∣n.choose k ∧ n%p<k ∧ ¬2^b≡2^(n%p) [MOD p] := by
  by_contra! none
  have lot : height A≤k := (Nat.lt_pow_self (by decide : 1<2)).le.trans big
  have wide := (enough pos lot).2.1
  exact small.not_ge (high_width (b:=b) pos big
    ⟨by omega,past,room,fun p hp gt dv => none p hp gt dv (small_remainder hp gt dv)⟩)

end Window.Beyond
