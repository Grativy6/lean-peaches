import Counting
import Transfer
import Search

namespace Window.Rung
open Window.K Window.Warning Window.Census Window.Samples Window.Settling Finset

-- Count all hits below each double-exponential horizon. The constant
-- covers the initial low-count cases just once, independently of J.
def Thin (k : ℕ) : Prop :=
  ∃ B : ℕ, ∀ (J : ℕ) (s : Finset ℕ),
    (∀ n ∈ s, n < 2^(k.log2+precision J) ∧ Extra n k) →
    s.card ≤ B+k*(J+1)

theorem tiny_if_fixed {k : ℕ} (hk : 2≤k) (h : Fixed k (fun _ => 0)) : Thin k := by
  have coh : Stream (fun _ => 0) := fun _ _ _ => Nat.ModEq.refl _
  obtain ⟨B,c,_,p⟩ := (passed_iff_fixed (by omega : 0<k) coh).mpr h
  exact ⟨B,fun _ s hs => all_prices hk p s hs⟩

theorem tiny_if_stays (k : ℕ) (hk : 2≤k)
    (h : stays k 0 (by omega) = true) : Thin k :=
  tiny_if_fixed hk ((stays_iff _ _ _).mp h)

theorem tiny_if_resultant {k : ℕ} (hk : 2≤k) (ok : testNumber k 0 ≠ 0) : Thin k :=
  tiny_if_fixed hk (fixed_constant (by omega) ok)

theorem tiny_prime {p : ℕ} (hp : p.Prime) : Thin p :=
  tiny_if_fixed hp.two_le (prime_constant _ _ hp)

theorem tiny_neighbours {p : ℕ} (hp : p.Prime) (odd : 2<p) :
    Thin (p+1) ∧ Thin (p+3) := by
  have near (k : ℕ) (le : 2 ≤ k) (ok : ∃ J c, Settled k J c) : Thin k :=
    tiny_if_stays k le ((zero_decision _ _).mpr ok)
  exact ⟨near _ (by omega) (even_after hp odd).1,near _ (by omega) (even_after hp odd).2⟩

theorem tiny_offset {p h : ℕ} (hp : p.Prime) (odd : 2<p) (lt : h<p)
    (ok : ¬(p:ℤ) ∣ testNumber h 0) : Thin (p+h) :=
  tiny_if_resultant (by omega) (offset hp odd lt ok)

theorem big_window (k J : ℕ) (hk : 2≤k) :
    2^(2^J-1) ≤ 2^(k.log2+precision J) := by
  have h := (Nat.le_log2 (by omega : k≠0)).mpr (show 2^1 ≤ k from hk)
  apply Nat.pow_le_pow_right (by decide)
  rw [precision,Nat.pow_succ]
  omega

theorem count_to (k : ℕ) (hk : 2≤k) (thin : Thin k) :
    ∃ B : ℕ, ∀ N : ℕ, ∀ s : Finset ℕ, (∀ n ∈ s, n ≤ N ∧ Extra n k) →
      s.card ≤ B+k*(N.log2.log2+3) := by
  obtain ⟨B,h⟩ := thin
  refine ⟨B,fun N s hs => ?_⟩
  apply h (N.log2.log2+2)
  intro n hn
  refine ⟨?_,(hs n hn).2⟩
  apply lt_of_lt_of_le _ (big_window _ _ hk)
  have e := Nat.lt_log2_self (n:=N.log2)
  rw [Nat.pow_succ] at e
  have p := Nat.two_pow_pos N.log2.log2
  apply lt_of_lt_of_le ((hs n hn).1.trans_lt Nat.lt_log2_self)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.pow_add]
  omega

end Window.Rung
