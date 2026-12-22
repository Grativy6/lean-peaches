import Exclusion8
import SevenSwaps

namespace Window.Warning
open Window.K

-- The earlier pairing gives exactly the increment of the degree-eight count.
theorem seven_polynomial (n : ℕ) :
    5040 * (ways n 7:ℤ) = (n+1:ℤ) * ((n+1:ℤ)^6 - 21*(n+1:ℤ)^5 + 217*(n+1:ℤ)^4 -
      1155*(n+1:ℤ)^3 + 3934*(n+1:ℤ)^2 - 6384*(n+1:ℤ) + 8448) := by
  have a := congrArg (fun m : ℕ => (m:ℤ)) (seven_factor n)
  have b := congrArg (fun m : ℕ => (m:ℤ)) (seven_expand n)
  unfold oddPart evenPart at b
  push_cast at a b
  linear_combination 48*a + ((n:ℤ)+1)*b

theorem octic (n : ℕ) : 40320 * (ways n 8 : ℤ) = Eight.f (n:ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show ways (n+1) 8 = ways n 8 + ways n 7 from rfl]
    push_cast
    unfold Eight.f at *
    linear_combination ih + 8*seven_polynomial n

private theorem growth (n : ℤ) (ge : 40 ≤ n) : n^8 ≤ 2 * Eight.f n := by
  unfold Eight.f
  have p : 0 ≤ n := by omega
  linarith only [mul_nonneg (by omega : 0≤n-40) (show 0≤n^7 by positivity),
    mul_nonneg (by omega : 0≤420*n-2128) (show 0≤n^5 by positivity),
    mul_nonneg (by omega : 0≤7938*n-8680) (show 0≤n^3 by positivity),sq_nonneg n,p]

private theorem ceiling (n e b m : ℕ) (hm : 40 ≤ m) (h : Eight.f (n:ℤ) = 315 * 2^e)
    (le : e ≤ b) (big : 630*(2:ℤ)^b < (m:ℤ)^8) : n < m := by
  by_contra! ge
  have sub := growth (n:ℤ) (by omega)
  have a : (m:ℤ)^8 ≤ (n:ℤ)^8 := pow_le_pow_left₀ (by positivity) (by omega) _
  have bnd : (2:ℤ)^e ≤ 2^b := pow_le_pow_right₀ (by norm_num) le
  linarith only [sub,h,a,bnd,big]

private theorem low_table :
    ∀ n : Fin 40, 8 < n.val →
      Eight.f (n.val:ℤ) = 315*2^((Eight.f (n.val:ℤ) / 315).toNat.log2) → n.val=17 := by
  decide +kernel

-- At e ≥ 25 every possible ending is larger than the entire allowed
-- run count for e < 108. There is no middle-range search.
theorem middle_impossible (n e : ℕ) (h : Eight.f (n:ℤ) = 315*2^e)
    (mid : 25 ≤ e) (lt : e < 108) : False := by
  have tab : ∀ i : Eight.I, 32768 ≤ Eight.seed i % 2097152 := by decide +kernel
  have lo := ceiling n e 107 32768 (by decide) h (by omega) (by decide)
  have big : (2:ℤ)^(21+4) ∣ Eight.f (n:ℤ) := by
    rw [h]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ mid) _
  obtain ⟨i,hx⟩ := Eight.matches_seed n 21 (by decide) (by decide) big
  have w : (n:ℤ) % 2097152 = Eight.seed i % 2097152 := hx
  have := tab i
  omega

theorem only_seventeen (n e : ℕ) (hn : 8 < n)
    (h : Eight.f (n:ℤ) = 315*2^e) : n = 17 := by
  by_cases hi : 108 ≤ e
  · exact False.elim (Eight.high_impossible n e hi h)
  by_cases mid : 25 ≤ e
  · exact False.elim (middle_impossible n e h mid (by omega))
  have lo := ceiling n e 24 40 (by decide) h (by omega) (by decide)
  apply low_table ⟨n,lo⟩ hn
  change Eight.f (n:ℤ) = 315*2^((Eight.f (n:ℤ)/315).toNat.log2)
  rw [h,Int.mul_ediv_cancel_left _ (by decide)]
  have p : ((2:ℤ)^e).toNat = 2^e := by
    rw [show (2:ℤ)^e = ((2^e:ℕ):ℤ) by push_cast; rfl,Int.toNat_natCast]
  rw [p,Nat.log2_two_pow]

theorem eight_iff (n : ℕ) : Extra n 8 ↔ n = 17 := by
  constructor
  · intro more
    obtain ⟨hn,b,eq⟩ := (power_iff n 8).mp more
    apply only_seventeen n (b+7) hn
    rw [← octic,eq,pow_add]
    push_cast
    ring
  · rintro rfl
    exact halfway 8

#print axioms octic
#print axioms middle_impossible
#print axioms only_seventeen
#print axioms eight_iff
end Window.Warning
