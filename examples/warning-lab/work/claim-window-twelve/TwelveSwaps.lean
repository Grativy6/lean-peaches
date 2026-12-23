import Exclusion12
import FiveSwaps

namespace Window.Warning
open Window.K
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

-- Count marked subsets in two ways, keeping the subtraction in ℤ.
private theorem step12 (n j : ℕ) :
    ((j:ℤ)+1)*choose n (j+1) = ((n:ℤ)-j)*choose n j := by
  have h := congrArg (fun m : ℕ => (m:ℤ)) (adjacent n j)
  push_cast at h
  linear_combination h

set_option maxHeartbeats 3200000 in
theorem twelve_polynomial (n : ℕ) : 479001600 * (ways n 12 : ℤ) = Twelve.f (n:ℤ) := by
  have e0 : 1*(choose n 0:ℤ) = 1 := by simp [choose]
  have e1 : 1*(choose n 1:ℤ) = ((n:ℤ)-0) := by
    have h := step12 n 0
    norm_num at h
    linear_combination 1 * h + ((n:ℤ)-0) * e0
  have e2 : 2*(choose n 2:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1) := by
    have h := step12 n 1
    norm_num at h
    linear_combination 1 * h + ((n:ℤ)-1) * e1
  have e3 : 6*(choose n 3:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2) := by
    have h := step12 n 2
    norm_num at h
    linear_combination 2 * h + ((n:ℤ)-2) * e2
  have e4 : 24*(choose n 4:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3) := by
    have h := step12 n 3
    norm_num at h
    linear_combination 6 * h + ((n:ℤ)-3) * e3
  have e5 : 120*(choose n 5:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4) := by
    have h := step12 n 4
    norm_num at h
    linear_combination 24 * h + ((n:ℤ)-4) * e4
  have e6 : 720*(choose n 6:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4)*((n:ℤ)-5) := by
    have h := step12 n 5
    norm_num at h
    linear_combination 120 * h + ((n:ℤ)-5) * e5
  have e7 : 5040*(choose n 7:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4)*((n:ℤ)-5)*((n:ℤ)-6) := by
    have h := step12 n 6
    norm_num at h
    linear_combination 720 * h + ((n:ℤ)-6) * e6
  have e8 : 40320*(choose n 8:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4)*((n:ℤ)-5)*((n:ℤ)-6)*((n:ℤ)-7) := by
    have h := step12 n 7
    norm_num at h
    linear_combination 5040 * h + ((n:ℤ)-7) * e7
  have e9 : 362880*(choose n 9:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4)*((n:ℤ)-5)*((n:ℤ)-6)*((n:ℤ)-7)*((n:ℤ)-8) := by
    have h := step12 n 8
    norm_num at h
    linear_combination 40320 * h + ((n:ℤ)-8) * e8
  have e10 : 3628800*(choose n 10:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4)*((n:ℤ)-5)*((n:ℤ)-6)*((n:ℤ)-7)*((n:ℤ)-8)*((n:ℤ)-9) := by
    have h := step12 n 9
    norm_num at h
    linear_combination 362880 * h + ((n:ℤ)-9) * e9
  have e11 : 39916800*(choose n 11:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4)*((n:ℤ)-5)*((n:ℤ)-6)*((n:ℤ)-7)*((n:ℤ)-8)*((n:ℤ)-9)*((n:ℤ)-10) := by
    have h := step12 n 10
    norm_num at h
    linear_combination 3628800 * h + ((n:ℤ)-10) * e10
  have e12 : 479001600*(choose n 12:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4)*((n:ℤ)-5)*((n:ℤ)-6)*((n:ℤ)-7)*((n:ℤ)-8)*((n:ℤ)-9)*((n:ℤ)-10)*((n:ℤ)-11) := by
    have h := step12 n 11
    norm_num at h
    linear_combination 39916800 * h + ((n:ℤ)-11) * e11
  rw [increment n 11,increment n 10,increment n 9,increment n 8,increment n 7,increment n 6,increment n 5,increment n 4,increment n 3,increment n 2,increment n 1,increment n 0,zero_limit]
  unfold Twelve.f
  push_cast
  linear_combination 479001600 * e1 + 239500800 * e2 + 79833600 * e3 + 19958400 * e4 + 3991680 * e5 + 665280 * e6 + 95040 * e7 + 11880 * e8 + 1320 * e9 + 132 * e10 + 12 * e11 + 1 * e12

private theorem growth12 (n : ℤ) (ge : 108 ≤ n) : n^12 ≤ 2 * Twelve.f n := by
  unfold Twelve.f
  have p : 0 ≤ n := by omega
  linarith only [mul_nonneg (by omega : 0≤n-108) (show 0≤n^11 by positivity),
    mul_nonneg (by omega : 0≤2794*n-42900) (show 0≤n^9 by positivity),
    mul_nonneg (by omega : 0≤437646*n-3017124) (show 0≤n^7 by positivity),
    mul_nonneg (by omega : 0≤14748382*n-47102220) (show 0≤n^5 by positivity),
    mul_nonneg (by omega : 0≤116413352*n-96613968) (show 0≤n^3 by positivity),sq_nonneg n,p]

private theorem ceiling12 (n e b m : ℕ) (hm : 108 ≤ m) (h : Twelve.f (n:ℤ) = 467775 * 2^e)
    (le : e ≤ b) (big : 935550*(2:ℤ)^b < (m:ℤ)^12) : n < m := by
  by_contra! ge
  have sub := growth12 (n:ℤ) (by omega)
  have a : (m:ℤ)^12 ≤ (n:ℤ)^12 := pow_le_pow_left₀ (by positivity) (by omega) _
  have bnd : (2:ℤ)^e ≤ 2^b := pow_le_pow_right₀ (by norm_num) le
  linarith only [sub,h,a,bnd,big]

private theorem low_table12 :
    ∀ n : Fin 108, 12 < n.val →
      Twelve.f (n.val:ℤ) = 467775*2^((Twelve.f (n.val:ℤ) / 467775).toNat.log2) → n.val=25 := by
  decide +kernel

theorem middle_twelve (n e : ℕ) (h : Twelve.f (n:ℤ) = 467775*2^e)
    (mid : 50 ≤ e) (lt : e < 425) : False := by
  have tab : ∀ i : Twelve.I, 137438953472 ≤ Twelve.seed i % 2199023255552 := by decide +kernel
  have lo := ceiling12 n e 424 137438953472 (by decide) h (by omega) (by decide)
  have big : (2:ℤ)^(41+9) ∣ Twelve.f (n:ℤ) := by
    rw [h]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ mid) _
  obtain ⟨i,hx⟩ := Twelve.matches_seed n 41 (by decide) (by decide) big
  have w : (n:ℤ) % 2199023255552 = Twelve.seed i % 2199023255552 := hx
  have := tab i
  omega

theorem only_twenty_five (n e : ℕ) (hn : 12 < n)
    (h : Twelve.f (n:ℤ) = 467775*2^e) : n = 25 := by
  by_cases hi : 425 ≤ e
  · exact False.elim (Twelve.high_impossible n e hi h)
  by_cases mid : 50 ≤ e
  · exact False.elim (middle_twelve n e h mid (by omega))
  have lo := ceiling12 n e 49 108 (by decide) h (by omega) (by decide)
  apply low_table12 ⟨n,lo⟩ hn
  change Twelve.f (n:ℤ) = 467775*2^((Twelve.f (n:ℤ)/467775).toNat.log2)
  rw [h,Int.mul_ediv_cancel_left _ (by decide)]
  have p : ((2:ℤ)^e).toNat = 2^e := by
    rw [show (2:ℤ)^e = ((2^e:ℕ):ℤ) by push_cast; rfl,Int.toNat_natCast]
  rw [p,Nat.log2_two_pow]

theorem twelve_iff (n : ℕ) : Extra n 12 ↔ n = 25 := by
  constructor
  · intro more
    obtain ⟨hn,b,eq⟩ := (power_iff n 12).mp more
    apply only_twenty_five n (b+10) hn
    rw [← twelve_polynomial,eq,pow_add]
    push_cast
    ring
  · rintro rfl
    exact halfway 12

#print axioms twelve_polynomial
#print axioms middle_twelve
#print axioms only_twenty_five
#print axioms twelve_iff
end Window.Warning
