import Curvature

namespace Window.Samples
open Window.K Window.Warning

def stride (m a : ℕ) := 2^(m+a)
def slope (k r q : ℕ) := ways (r+q) k - ways r k
def forecast (k r q t : ℕ) := ways r k + t * slope k r q

theorem cast_slope (k r q : ℕ) : (slope k r q:ℤ) = delta q total r k :=
  Int.ofNat_sub (ways_mono_runs _ _ _ (by omega))

theorem same_slope (m a k r t : ℕ) (hi : k < 2*2^m) :
    (2:ℤ)^(2*a+2) ∣ delta (stride m a) total (r+stride m a*t) k -
      delta (stride m a) total r k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    have e := dvd_add (two_extra m a (r+stride m a*t) _ hi) ih
    unfold stride curve delta at e
    rw [sub_add_sub_cancel] at e
    exact e

theorem two_readings (m a k r t : ℕ) (hi : k < 2*2^m) :
    forecast k r (stride m a) t ≡ ways (r+stride m a*t) k [MOD 2^(2*a+2)] := by
  rw [Nat.modEq_iff_dvd,forecast]
  push_cast
  rw [cast_slope]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.cast_succ]
    have e := dvd_add ih (same_slope m a k r t hi)
    refine e.trans (dvd_of_eq ?_)
    unfold delta total
    ring

theorem one_too_many (m a n k : ℕ) (lo : 2^(m+1) ≤ k) :
    ∃ j ≤ k-2^(m+1), ¬ forecast k (n+j) (stride (m+1) a) 2 ≡
      ways ((n+j)+stride (m+1) a*2) k [MOD 2^(2*a+3)] := by
  obtain ⟨j,le,miss⟩ := one_witness m a n k lo
  refine ⟨j,le,fun h => miss ?_⟩
  rw [Nat.modEq_iff_dvd,forecast,Nat.mul_two,←Nat.add_assoc] at h
  push_cast at h
  rw [cast_slope] at h
  refine h.trans (dvd_of_eq ?_)
  unfold curve delta total stride
  ring

-- With a power-of-two allowance at least two, the first unearned
-- digit at the third sample is always the *opposite* of the prediction.
theorem opposite (m a n : ℕ) :
    forecast (2^(m+1)) n (stride (m+1) a) 2 + 2^(2*a+2) ≡
        ways (n+stride (m+1) a*2) (2^(m+1)) [MOD 2^(2*a+3)] := by
  rw [Nat.modEq_iff_dvd,forecast,Nat.mul_two,←Nat.add_assoc]
  push_cast
  rw [cast_slope]
  refine (sharp_corner m a n).trans (dvd_of_eq ?_)
  unfold curve delta total stride
  ring

theorem exact_precision (m a k b start : ℕ) (lo : 2^(m+1) ≤ k) (hi : k < 2*2^(m+1)) :
    (∀ r ≥ start, ∀ t, forecast k r (stride (m+1) a) t ≡
      ways (r+stride (m+1) a*t) k [MOD 2^b]) ↔ b ≤ 2*a+2 := by
  constructor
  · intro h
    by_contra! gt
    obtain ⟨j,_,fail⟩ := one_too_many m a start k lo
    exact fail ((h (start+j) (by omega) 2).of_dvd (Nat.pow_dvd_pow _ gt))
  · exact fun le r _ t => (two_readings _ _ _ _ _ hi).of_dvd (Nat.pow_dvd_pow _ le)

theorem straight (n q t : ℕ) :
    forecast 1 n q t = ways (n+q*t) 1 ∧ forecast 0 n q t = ways (n+q*t) 0 := by
  simp [forecast,slope,one_count,zero_limit,show n+q+1-(n+1)=q by omega]
  ring

end Window.Samples
