import Pair

/-! For known length, below both the true remnant threshold and the
cyclic threshold, even the prior prime report is unnecessary. -/
namespace LostDigits
open Finset Seven BinarySlices.Ticket

theorem separate_multiples {q u k : ℕ} (part : u ∣ q) (odd : Odd u) (big : 5 ≤ u)
    {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (ne : a ≠ b) :
    ¬ a*2^k ≡ b*2^k [MOD q] := by
  intro eq
  rw [mul_comm a,mul_comm b] at eq
  have cop := (Nat.coprime_two_left.mpr odd).symm.pow_right k
  exact ne ((Nat.ModEq.cancel_left_of_coprime cop (eq.of_dvd part)).eq_of_lt_of_lt
    (by omega) (by omega))

theorem recover {v u k d : ℕ} (pv : 1 ≤ v) (odd : Odd u) (big : 5 ≤ u)
    (hk : 1 ≤ k) (source : d < 2*2^k) (budget : d+2 < 2*2^v)
    {i j : Model} {r s : Finset ℕ} (hr : stretch d (row (2^k) i) r)
    (hs : stretch d (row (2^k) j) s) (same : hist (2^v*u) r = hist (2^v*u) s) :
    i = j := by
  have hm := lower hk
  have p := lower pv
  have wide : 5*2^v ≤ 2^v*u := by rw [mul_comm 5]; exact Nat.mul_le_mul_left _ big
  by_cases h : v ≤ k
  case neg =>
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show k < v by omega)
    exact exact_list hm (by omega) source hr hs same
  have tm := pow_dvd_pow 2 h
  have tq := dvd_mul_right (2^v) u
  have part := dvd_mul_left u (2^v)
  have ok := sufficient (dvd_trans (dvd_pow_self _ (by omega : v ≠ 0)) tq) part odd big hk
  have A : Outer (2^v*u) (2^v) (2^k) 0 (4*2^k) 0 := by
    refine ⟨?_,dvd_mul_of_dvd_right tm _,dvd_zero _,by omega,?_⟩
    · have e : right (2^k) 0 = 4*2^k := by simp [right,left]
      rw [holes,e]
      exact Finset.pair_comm _ _
    simpa only [zero_mul] using separate_multiples (k:=k) part odd big
      (a:=4) (b:=0) (by decide) (by decide) (by decide)
  have B : Outer (2^v*u) (2^v) (2^k) 1 (2^k) (3*2^k) := by
    refine ⟨?_,tm,dvd_mul_of_dvd_right tm _,by omega,?_⟩
    · have e : right (2^k) 1 = 3*2^k+1 := by norm_num [right,left]; omega
      simp [holes,e,left]
    simpa only [one_mul] using separate_multiples (k:=k) part odd big
      (a:=1) (b:=3) (by decide) (by decide) (by decide)
  fin_cases i <;> fin_cases j <;> try rfl
  · exact False.elim (incompatible (by omega) wide
      (traces hm ok p tq budget (by decide) A hr hs same).1
      (traces hm ok p tq budget (by decide) B hs hr same.symm).1)
  · exact False.elim (away hm ok p tq tm wide budget (by decide) A hr hs same)
  · exact False.elim (incompatible (by omega) wide
      (traces hm ok p tq budget (by decide) A hs hr same.symm).1
      (traces hm ok p tq budget (by decide) B hr hs same).1)
  · exact False.elim (away hm ok p tq tm wide budget (by decide) B hr hs same)
  · exact False.elim (away hm ok p tq tm wide budget (by decide) A hs hr same.symm)
  exact False.elim (away hm ok p tq tm wide budget (by decide) B hs hr same.symm)
end LostDigits
