import Differences
import OldNumerator

namespace Window.Narrow
open Window.K Window.Warning Window.Block Window.Difference

-- At stride q the kth forward difference is a constant, including k=0.
theorem last_value (k r q t : ℕ) :
    diff q k (r+q*t) k = (q:ℤ)^k := by
  cases k with
  | zero => simp [diff,zero_limit]
  | succ k => exact last _ _ _

theorem step (k r q t j : ℕ) :
    diff q k (r+q*(t+1)) j = diff q k (r+q*t) j + diff q k (r+q*t) (j+1) := by
  rw [diff,Nat.mul_succ,←Nat.add_assoc]
  ring

-- Every difference along the strip is known modulo m if enough
-- initial values are known. The statement allows the zero modulus.
theorem extends_zero (k r q : ℕ) (m : ℤ) (z : ℤ)
    (samples : ∀ t≤k, m ∣ (ways (r+q*t) k:ℤ)-z) (t : ℕ) :
    m ∣ (ways (r+q*t) k:ℤ)-z := by
  let f := fun j i => diff q k (r+q*i) j - (if j=0 then z else 0)
  have forward (j i : ℕ) : f j (i+1) = f j i + f (j+1) i := by
    unfold f
    rw [step,ite_eq_right (by omega : j+1≠0)]
    ring
  have early (j i : ℕ) (lo : j+i≤k) : m ∣ f j i := by
    induction j generalizing i with
    | zero =>
      have h := samples i (by omega)
      simpa [f,diff] using h
    | succ j ih =>
      have h := dvd_sub (ih (i+1) (by omega)) (ih i (by omega))
      rwa [forward,add_sub_cancel_left] at h
  have all (i : ℕ) : ∀ j≤k, m ∣ f j i := by
    induction i with
    | zero => exact fun j h => early j 0 (by omega)
    | succ i ih =>
      intro j le
      rcases le.eq_or_lt with e|lt
      · subst j
        have h := early k 0 (by omega)
        unfold f at *
        rw [last_value] at h ⊢
        exact h
      rw [forward]
      exact dvd_add (ih j le) (ih _ lt)
  simpa [f,diff] using all t 0 (Nat.zero_le _)

theorem extend_mod (k r q m z : ℕ)
    (samples : ∀ t≤k, z ≡ ways (r+q*t) k [MOD m]) (t : ℕ) :
    z ≡ ways (r+q*t) k [MOD m] := by
  simp only [Nat.modEq_iff_dvd] at samples ⊢
  exact extends_zero k r q _ _ samples t

def zeros (k n : ℕ) := (along n k).2.trailingZeros

theorem amount (k n : ℕ) : zeros k n = (ways n k).trailingZeros := by
  rw [zeros,along_exact]

theorem depth (k n : ℕ) : HasDepth (ways n k) (zeros k n) := by
  rw [amount]
  exact true_depth (positive _ _)

theorem residue {n b : ℕ} (h : HasDepth n b) : n % 2^(b+1) = 2^b := by
  obtain ⟨m,odd,e⟩ := depth_form h
  rw [e,pow_succ,Nat.mul_mod_mul_left,Nat.odd_iff.mp odd,Nat.mul_one]

theorem under_iff {k n b : ℕ} :
    b ≤ zeros k n ↔ 2^b ∣ ways n k := by
  obtain ⟨a,r⟩ := depth k n
  exact ⟨fun h => dvd_trans (Nat.pow_dvd_pow _ h) a,
    fun d => le_of_not_gt fun lt => r (dvd_trans (Nat.pow_dvd_pow _ lt) d)⟩

theorem stable (k r q : ℕ) (h : ∀ i≤k, zeros k (r+q*i)=zeros k r) (t : ℕ) :
    zeros k (r+q*t)=zeros k r := by
  let b := zeros k r
  have e := extend_mod k r q (2^(b+1)) (ways r k) (by
    intro i le
    have u := depth k (r+q*i)
    rw [h i le] at u
    exact (residue (depth k r)).trans (residue u).symm) t
  have l : b≤zeros k (r+q*t) := under_iff.mpr
    ((e.dvd_iff (Nat.pow_dvd_pow _ (Nat.le_succ _))).mp (depth _ _).1)
  have u : ¬ b+1≤zeros k (r+q*t) :=
    fun v => (depth k r).2 ((e.dvd_iff (dvd_refl _)).mpr (under_iff.mp v))
  change _=b
  omega

theorem strict_depth {k r n : ℕ} (hk : 0<k) (lt : r<n) (h : Extra n k) :
    zeros k r < zeros k n := by
  obtain ⟨_,b,e⟩ := (power_iff _ _).mp h
  have a := Nat.le_of_dvd (positive r k) (depth k r).1
  have low := a.trans_lt (Lift.strict_runs k _ _ hk lt)
  rw [e] at low
  have small := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp low
  exact small.trans_le (under_iff.mpr ⟨1,by rw [e,Nat.mul_one]⟩)

end Window.Narrow
