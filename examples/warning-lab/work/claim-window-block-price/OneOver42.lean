import ShortThreshold
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 4096
variable {n k b a c s : ℕ}

def Outruns (k n c : ℕ) := k^85 < (2^c*n)^42

theorem Outruns.weaker (h : Outruns k n a) (le : a≤c) : Outruns k n c :=
  h.trans_le (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)) _)

theorem power_from_scale (pos : 0<k) (high : k<(2*width s)^84)
    (paid : (2^s*k)^2≤n) : Outruns k n 18 := by
  have step : 2*width s=2^9*2^s := by rw [scale,←mul_assoc];rfl
  unfold Outruns
  calc
    _ = k*k^84 := by rw [←pow_succ']
    _ < (2*width s)^84 * k^84 :=
      Nat.mul_lt_mul_of_pos_right high (by positivity)
    _ = (2^18*((2^s*k)^2))^42 := by
      rw [step,←mul_pow,mul_assoc,show (84:ℕ)=2*42 from rfl,pow_mul]
      congr 1
      rw [mul_pow,←pow_mul 2 9]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ paid) _

theorem power_main (large : 2^672≤k) (hit : Extra n k) (no : n≠2*k+1) :
    Outruns k n 18 := by
  have start : 2^startAt 0≤k := large
  obtain ⟨s,_,lo,high⟩ := bracket_window start
  have cost : 2^startAt s≤k := by
    rw [startAt,mul_comm 84,pow_mul]
    exact lo
  exact power_from_scale ((Nat.two_pow_pos _).trans_le large) high (at_scale cost hit no)

theorem earlier {v : ℕ} (pos : 0<k) (small : k<2^(v*42)) (base : k^2≤2^a*n) :
    Outruns k n (v+a) := by
  unfold Outruns
  calc
    _ = k*(k^2)^42 := by rw [←pow_mul,←pow_succ']
    _ < 2^(v*42)*(k^2)^42 := Nat.mul_lt_mul_of_pos_right small (by positivity)
    _ ≤ 2^(v*42)*(2^a*n)^42 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)
    _ = _ := by rw [pow_add,mul_assoc,mul_pow (2^v),←pow_mul]

theorem power_long (pos : 0<k) (hit : Extra n k) (no : n≠2*k+1)
    (long : 2^511≤n ∨ 2^279≤k) : Outruns k n 24 := by
  by_cases big : 2^672≤k
  · exact (power_main big hit no).weaker (by decide)
  have paid : k^2≤2^8*n := by
    rcases long with g|g
    · exact (later_long pos hit no g).le
    exact (later_wide g hit no).le
  exact earlier (v:=16) (a:=8) pos (Nat.lt_of_not_ge big) paid

theorem power_all (pos : 0<k) (hit : Extra n k) (no : n≠2*k+1) :
    Outruns k n 53 := by
  by_cases big : 2^279≤k
  · exact (power_long pos hit no (Or.inr big)).weaker (by decide)
  exact earlier (v:=7) (a:=46) pos
    ((Nat.lt_of_not_ge big).trans_le (Nat.pow_le_pow_right (by decide) (by decide)))
    ((alternative pos hit).resolve_left no).2.le

theorem either_price (pos : 0<k)
    (cases : (2^53*n)^42≤k^85 ∨ ((2^511≤n ∨ 2^279≤k) ∧ (2^24*n)^42≤k^85) ∨
      (2^672≤k ∧ (2^18*n)^42≤k^85)) : Extra n k ↔ n=2*k+1 := by
  refine ⟨fun hit => ?_,fun e => e.symm ▸ halfway k⟩
  by_contra no
  rcases cases with le|⟨long,le⟩|⟨big,le⟩
  · exact (power_all pos hit no).not_ge le
  · exact (power_long pos hit no long).not_ge le
  exact (power_main big hit no).not_ge le

theorem binomial_price (pos : 0<k) (cut : (2^53*n)^42≤k^85) :
    (∃ b : ℕ,(∑ j∈range (k+1),n.choose j)=2^b) ↔ n≤k ∨ n=2*k+1 := by
  rw [←standard_count]
  by_cases small : n≤k
  · exact iff_of_true ⟨n,saturated _ _ small⟩ (Or.inl small)
  rw [←either_price pos (Or.inl cut),power_iff,and_iff_right (by omega : k<n),or_iff_right small]

end Window.BlockPrice
