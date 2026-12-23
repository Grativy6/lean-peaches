import Exclusion10
import FiveSwaps

namespace Window.Warning
open Window.K

-- Count marked subsets in two ways, keeping the subtraction in ℤ.
private theorem step10 (n j : ℕ) :
    ((j:ℤ)+1)*choose n (j+1) = ((n:ℤ)-j)*choose n j := by
  have h := congrArg (fun m : ℕ => (m:ℤ)) (adjacent n j)
  push_cast at h
  linear_combination h

set_option maxHeartbeats 1500000 in
theorem decic (n : ℕ) : 3628800 * (ways n 10 : ℤ) = Ten.f (n:ℤ) := by
  have e0 : 1*(choose n 0:ℤ) = 1 := by simp [choose]
  have e1 : 1*(choose n 1:ℤ) = ((n:ℤ)-0) := by
    have h := step10 n 0
    norm_num at h
    linear_combination 1 * h + ((n:ℤ)-0) * e0
  have e2 : 2*(choose n 2:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1) := by
    have h := step10 n 1
    norm_num at h
    linear_combination 1 * h + ((n:ℤ)-1) * e1
  have e3 : 6*(choose n 3:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2) := by
    have h := step10 n 2
    norm_num at h
    linear_combination 2 * h + ((n:ℤ)-2) * e2
  have e4 : 24*(choose n 4:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3) := by
    have h := step10 n 3
    norm_num at h
    linear_combination 6 * h + ((n:ℤ)-3) * e3
  have e5 : 120*(choose n 5:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4) := by
    have h := step10 n 4
    norm_num at h
    linear_combination 24 * h + ((n:ℤ)-4) * e4
  have e6 : 720*(choose n 6:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4)*((n:ℤ)-5) := by
    have h := step10 n 5
    norm_num at h
    linear_combination 120 * h + ((n:ℤ)-5) * e5
  have e7 : 5040*(choose n 7:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4)*((n:ℤ)-5)*((n:ℤ)-6) := by
    have h := step10 n 6
    norm_num at h
    linear_combination 720 * h + ((n:ℤ)-6) * e6
  have e8 : 40320*(choose n 8:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4)*((n:ℤ)-5)*((n:ℤ)-6)*((n:ℤ)-7) := by
    have h := step10 n 7
    norm_num at h
    linear_combination 5040 * h + ((n:ℤ)-7) * e7
  have e9 : 362880*(choose n 9:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4)*((n:ℤ)-5)*((n:ℤ)-6)*((n:ℤ)-7)*((n:ℤ)-8) := by
    have h := step10 n 8
    norm_num at h
    linear_combination 40320 * h + ((n:ℤ)-8) * e8
  have e10 : 3628800*(choose n 10:ℤ) = ((n:ℤ)-0)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3)*((n:ℤ)-4)*((n:ℤ)-5)*((n:ℤ)-6)*((n:ℤ)-7)*((n:ℤ)-8)*((n:ℤ)-9) := by
    have h := step10 n 9
    norm_num at h
    linear_combination 362880 * h + ((n:ℤ)-9) * e9
  rw [increment n 9,increment n 8,increment n 7,increment n 6,increment n 5,increment n 4,increment n 3,increment n 2,increment n 1,increment n 0,zero_limit]
  unfold Ten.f
  push_cast
  linear_combination 3628800 * e1 + 1814400 * e2 + 604800 * e3 + 151200 * e4 + 30240 * e5 + 5040 * e6 + 720 * e7 + 90 * e8 + 10 * e9 + 1 * e10

private theorem growth10 (n : ℤ) (ge : 70 ≤ n) : n^10 ≤ 2 * Ten.f n := by
  unfold Ten.f
  have p : 0 ≤ n := by omega
  linarith only [mul_nonneg (by omega : 0≤n-70) (show 0≤n^9 by positivity),
    mul_nonneg (by omega : 0≤1200*n-11580) (show 0≤n^7 by positivity),
    mul_nonneg (by omega : 0≤73626*n-281190) (show 0≤n^5 by positivity),
    mul_nonneg (by omega : 0≤816100*n-764120) (show 0≤n^3 by positivity),sq_nonneg n,p]

private theorem ceiling10 (n e b m : ℕ) (hm : 70 ≤ m) (h : Ten.f (n:ℤ) = 14175 * 2^e)
    (le : e ≤ b) (big : 28350*(2:ℤ)^b < (m:ℤ)^10) : n < m := by
  by_contra! ge
  have sub := growth10 (n:ℤ) (by omega)
  have a : (m:ℤ)^10 ≤ (n:ℤ)^10 := pow_le_pow_left₀ (by positivity) (by omega) _
  have bnd : (2:ℤ)^e ≤ 2^b := pow_le_pow_right₀ (by norm_num) le
  linarith only [sub,h,a,bnd,big]

private theorem low_table10 :
    ∀ n : Fin 70, 10 < n.val →
      Ten.f (n.val:ℤ) = 14175*2^((Ten.f (n.val:ℤ) / 14175).toNat.log2) → n.val=21 := by
  decide +kernel

theorem middle_ten (n e : ℕ) (h : Ten.f (n:ℤ) = 14175*2^e)
    (mid : 40 ≤ e) (lt : e < 104) : False := by
  have tab : ∀ i : Ten.I, 4096 ≤ Ten.seed i % 4294967296 := by decide +kernel
  have lo := ceiling10 n e 103 4096 (by decide) h (by omega) (by decide)
  have big : (2:ℤ)^(32+8) ∣ Ten.f (n:ℤ) := by
    rw [h]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ mid) _
  obtain ⟨i,hx⟩ := Ten.matches_seed n 32 (by decide) (by decide) big
  have w : (n:ℤ) % 4294967296 = Ten.seed i % 4294967296 := hx
  have := tab i
  omega

theorem only_twenty_one (n e : ℕ) (hn : 10 < n)
    (h : Ten.f (n:ℤ) = 14175*2^e) : n = 21 := by
  by_cases hi : 104 ≤ e
  · exact False.elim (Ten.high_impossible n e hi h)
  by_cases mid : 40 ≤ e
  · exact False.elim (middle_ten n e h mid (by omega))
  have lo := ceiling10 n e 39 70 (by decide) h (by omega) (by decide)
  apply low_table10 ⟨n,lo⟩ hn
  change Ten.f (n:ℤ) = 14175*2^((Ten.f (n:ℤ)/14175).toNat.log2)
  rw [h,Int.mul_ediv_cancel_left _ (by decide)]
  have p : ((2:ℤ)^e).toNat = 2^e := by
    rw [show (2:ℤ)^e = ((2^e:ℕ):ℤ) by push_cast; rfl,Int.toNat_natCast]
  rw [p,Nat.log2_two_pow]

theorem ten_iff (n : ℕ) : Extra n 10 ↔ n = 21 := by
  constructor
  · intro more
    obtain ⟨hn,b,eq⟩ := (power_iff n 10).mp more
    apply only_twenty_one n (b+8) hn
    rw [← decic,eq,pow_add]
    push_cast
    ring
  · rintro rfl
    exact halfway 10

#print axioms decic
#print axioms middle_ten
#print axioms only_twenty_one
#print axioms ten_iff
end Window.Warning
