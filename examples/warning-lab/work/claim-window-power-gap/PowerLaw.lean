import PowerEscape
noncomputable section
namespace Window.PowerGap
open Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

set_option maxRecDepth 8192
set_option exponentiation.threshold 16384

variable {n k b a c s : ℕ}

def Outruns (k n c : ℕ) := k^1025 < (2^c*n)^512

theorem Outruns.weaker (h : Outruns k n a) (le : a≤c) : Outruns k n c :=
  h.trans_le (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)) _)

theorem power_from_scale (pos : 0<k) (high : k<(2*breadth s)^1024)
    (paid : (2^s*k)^2≤n) : Outruns k n 18 := by
  have step : 2*breadth s=2^9*2^s := by rw [ratio,←mul_assoc];rfl
  unfold Outruns
  calc
    _ = k*k^1024 := by rw [←pow_succ']
    _ < (2*breadth s)^1024 * k^1024 :=
      Nat.mul_lt_mul_of_pos_right high (by positivity)
    _ = (2^18*((2^s*k)^2))^512 := by
      rw [step,←mul_pow,mul_assoc,show (1024:ℕ)=2*512 from rfl,pow_mul]
      congr 1
      rw [mul_pow,←pow_mul 2 9]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ paid) _

theorem power_main (large : 2^8192≤k) (hit : Extra n k) (no : n≠2*k+1) :
    Outruns k n 18 := by
  have start : 2^startAt 0≤k := large
  obtain ⟨s,_,lo,high⟩ := bracket_window start
  have cost : 2^startAt s≤k := by
    rw [startAt,mul_comm 1024,pow_mul]
    exact lo
  exact power_from_scale ((Nat.two_pow_pos _).trans_le large) high (at_scale cost hit no)

theorem earlier (pos : 0<k) (small : k<2^8192) (base : k^2≤2^a*n) :
    Outruns k n (16+a) := by
  unfold Outruns
  calc
    _ = k*(k^2)^512 := by rw [←pow_mul,←pow_succ']
    _ < 2^8192*(k^2)^512 := Nat.mul_lt_mul_of_pos_right small (by positivity)
    _ ≤ 2^8192*(2^a*n)^512 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)
    _ = _ := by rw [pow_add,mul_assoc,mul_pow (2^16),←pow_mul]

theorem power_long (pos : 0<k) (hit : Extra n k) (no : n≠2*k+1)
    (long : 2^511≤n ∨ 2^279≤k) : Outruns k n 24 := by
  by_cases big : 2^8192≤k
  · exact (power_main big hit no).weaker (by decide)
  have paid : k^2≤2^8*n := by
    rcases long with g|g
    · exact (later_long pos hit no g).le
    exact (later_wide g hit no).le
  exact earlier (a:=8) pos (Nat.lt_of_not_ge big) paid

theorem power_all (pos : 0<k) (hit : Extra n k) (no : n≠2*k+1) :
    Outruns k n 62 := by
  by_cases big : 2^8192≤k
  · exact (power_main big hit no).weaker (by decide)
  exact earlier (a:=46) pos (Nat.lt_of_not_ge big) ((alternative pos hit).resolve_left no).2.le

theorem either_price (pos : 0<k)
    (cases : (2^62*n)^512≤k^1025 ∨ ((2^511≤n ∨ 2^279≤k) ∧ (2^24*n)^512≤k^1025) ∨
      (2^8192≤k ∧ (2^18*n)^512≤k^1025)) : Extra n k ↔ n=2*k+1 := by
  refine ⟨fun hit => ?_,fun e => e.symm ▸ halfway k⟩
  by_contra no
  rcases cases with le|⟨long,le⟩|⟨big,le⟩
  · exact (power_all pos hit no).not_ge le
  · exact (power_long pos hit no long).not_ge le
  exact (power_main big hit no).not_ge le

theorem binomial_price (pos : 0<k) (cut : (2^62*n)^512≤k^1025) :
    (∃ b : ℕ,(∑ j∈range (k+1),n.choose j)=2^b) ↔ n≤k ∨ n=2*k+1 := by
  rw [←standard_count]
  by_cases small : n≤k
  · exact iff_of_true ⟨n,saturated _ _ small⟩ (Or.inl small)
  rw [←either_price pos (Or.inl cut),power_iff,and_iff_right (by omega : k<n),or_iff_right small]

end Window.PowerGap
