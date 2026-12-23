import ExactSquare
import FindAll
namespace Window.EvenRoot
open Window.Turn Window.K Window.Warning Window.Samples

theorem standard_choose (n j : ℕ) : Window.K.choose n j=n.choose j := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero => simp [Window.K.choose]
    | succ j => rw [Window.K.choose,Nat.choose_succ_succ,ih,ih]

theorem formula (n k : ℕ) : ways n k=∑ i∈Finset.range (k+1), n.choose i := by
  induction k with
  | zero => simp [zero_limit]
  | succ k ih => rw [increment,standard_choose,Finset.sum_range_succ,ih]

theorem price (n k : ℕ) : ways n k ≤ (n+1)^k := by
  induction k with
  | zero => simp [zero_limit]
  | succ k ih =>
    rw [increment,standard_choose,pow_succ, mul_add,mul_one,add_comm]
    apply add_le_add _ ih
    exact (Nat.choose_le_pow n _).trans (by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))

theorem exponent_room {n m b u : ℕ} (hit : ways n (2*m)=2^b) (hi : n<2^u) :
    b/2 ≤ m*u := by
  have b2 := (price n (2*m)).trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt hi) _)
  rw [hit,←pow_mul,mul_left_comm,mul_comm u m] at b2
  have := (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp b2
  omega

def Cleared (m p a : ℕ) := ∀ j<2, Perfect m j ∨ flags (signBit m) p (word m j p) a=0

theorem excludes {m p a u n : ℕ} (pos : 0<m) (ok : Cleared m p a)
    (fits : m*u+2^a≤p) (paid : size m (2^a) ≤ shift (2*m) n) (hi : n<2^u) :
    ¬Extra n (2*m) := by
  intro hit
  obtain ⟨_,b,e⟩ := (power_iff _ _).mp hit
  have f := exponent_room e hi
  rw [←Nat.mod_add_div b 2] at e
  exact (ok (b%2) (by omega)).elim (imperfect pos e paid)
    (tagged pos e paid (by omega : b/2+2^a≤p))

-- This identity keeps exceptions in the initial band.
theorem extend {m p a u B : ℕ} (pos : 0<m) (ok : Cleared m p a)
    (fits : m*u+2^a≤p) (init : size m (2^a)+2*m≤(B:ℤ)) (n : ℕ) (hi : n<2^u) :
    Extra n (2*m) ↔ n=2*(2*m)+1 ∨ n∈above (2*m) B := by
  by_cases lt : n<B
  · exact from_half n _ _ lt
  have no := excludes pos ok fits (ready_at (by omega : size m (2^a)+2*m≤(n:ℤ))) hi
  exact ⟨fun h => (no h).elim,by
    rintro (e|e)
    · exact e.symm ▸ halfway (2*m)
    · exact ((above_iff _ _ _).mp e).2.2⟩

end Window.EvenRoot
