import Exclusion6
import FiveSwaps

namespace Window.Warning
open Window.K

-- Reuse the paired count in the five-swap proof.
theorem five_polynomial (n : ℕ) :
    120 * (ways n 5 : ℤ) = (n+1:ℤ)*(120+n*(n-1:ℤ)*(20+(n-2:ℤ)*(n-3:ℤ))) := by
  match n with
  | 0 | 1 | 2 => rfl
  | s+3 =>
    have a := congrArg (fun m : ℕ => (m:ℤ)) (five_factor (s+3))
    have b := congrArg (fun m : ℕ => (m:ℤ)) (cofactor_formula s)
    push_cast at a b ⊢
    linear_combination 8*a + ((s:ℤ)+4)*b

theorem sextic (n : ℕ) : 720 * (ways n 6 : ℤ) = Six.f (n:ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show ways (n+1) 6 = ways n 6 + ways n 5 from rfl]
    push_cast
    unfold Six.f at *
    linear_combination ih + 6*five_polynomial n

private theorem growth (n : ℤ) (ge : 18 ≤ n) : n^6 ≤ 2 * Six.f n := by
  unfold Six.f
  have p : 0 ≤ n := by omega
  linarith only [mul_nonneg (by omega : 0≤n-18) (show 0≤n^5 by positivity),
    mul_nonneg (by omega : 0≤110*n-150) (show 0≤n^3 by positivity),sq_nonneg n,p]

private theorem ceiling (n e b m : ℕ) (hm : 18 ≤ m) (h : Six.f (n:ℤ) = 45 * 2^e)
    (le : e ≤ b) (big : 90*(2:ℤ)^b < (m:ℤ)^6) : n < m := by
  by_contra! ge
  have sub := growth (n:ℤ) (by omega)
  have a : (m:ℤ)^6 ≤ (n:ℤ)^6 := pow_le_pow_left₀ (by positivity) (by omega) _
  have bnd : (2:ℤ)^e ≤ 2^b := pow_le_pow_right₀ (by norm_num) le
  linarith only [sub,h,a,bnd,big]

private def Filled (n : ℤ) : Prop :=
  Six.f n = 45*2^((Six.f n / 45).toNat.log2)

private instance (n : ℤ) : Decidable (Filled n) := by unfold Filled; infer_instance

private theorem filled (n : ℤ) (e : ℕ) (h : Six.f n = 45*2^e) : Filled n := by
  unfold Filled
  rw [h,Int.mul_ediv_cancel_left _ (by decide)]
  have p : ((2:ℤ)^e).toNat = 2^e := by
    rw [show (2:ℤ)^e = ((2^e:ℕ):ℤ) by push_cast; rfl,Int.toNat_natCast]
  rw [p,Nat.log2_two_pow]

private theorem low_table :
    ∀ n : Fin 32, 6 < n.val → Filled (n.val:ℤ) → n.val = 13 := by decide +kernel

private theorem middle_table : ∀ i : Six.I, ¬ Filled (Six.seed i % 65536) := by
  decide +kernel

theorem only_thirteen (n e : ℕ) (hn : 6 < n)
    (h : Six.f (n:ℤ) = 45*2^e) : n = 13 := by
  by_cases hi : 76 ≤ e
  · exact False.elim (Six.high_impossible n e hi h)
  by_cases mid : 20 ≤ e
  · have lo := ceiling n e 75 65536 (by decide) h (by omega) (by decide)
    have big : 2^(16+4) ∣ Six.f (n:ℤ) := by
      rw [h]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ mid) _
    obtain ⟨i,hx⟩ := Six.matches_seed n 16 (by decide) (by decide) big
    have w : (n:ℤ) % 65536 = Six.seed i % 65536 := hx
    have ne : Six.seed i % 65536 = (n:ℤ) := by omega
    exact False.elim (middle_table i (ne.symm ▸ filled n e h))
  · have lo := ceiling n e 19 32 (by decide) h (by omega) (by decide)
    exact low_table ⟨n,lo⟩ hn (filled _ e h)

theorem six_iff (n : ℕ) : Extra n 6 ↔ n = 13 := by
  constructor
  · intro more
    obtain ⟨hn,b,eq⟩ := (power_iff n 6).mp more
    apply only_thirteen n (b+4) hn
    rw [← sextic,eq,pow_add]
    push_cast
    ring
  · rintro rfl
    exact halfway 6

#print axioms sextic
#print axioms only_thirteen
#print axioms six_iff
end Window.Warning
