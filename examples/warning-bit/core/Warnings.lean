import KSwaps
import Seven

namespace Window.Warning
open Window.K

def Extra (n k : Nat) : Prop := width (size n k true) = width (size n k false) + 1

theorem power_iff (n k : Nat) :
    Extra n k ↔ k < n ∧ ∃ b : Nat, ways n k = 2^b := by
  unfold Extra
  rw [warning_cost]
  have e : size n k false = ways n k := by simp [size]
  rw [e]
  split
  · rename_i h
    exact iff_of_true rfl ⟨h.1,_,h.2⟩
  · rename_i h
    refine iff_of_false (by omega) ?_
    rintro ⟨lt,b,p⟩
    apply h
    refine ⟨lt,?_⟩
    have eq := no_violation_possible b b (Nat.le_refl _)
    rw [eq.1] at eq
    rw [p,eq.2]

theorem zero_iff (n : Nat) : Extra n 0 ↔ 0 < n := by
  rw [power_iff,zero_limit]
  exact and_iff_left ⟨0,rfl⟩

theorem one_count (n : Nat) : ways n 1 = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show ways (n+1) 1 = ways n 1 + ways n 0 from rfl, ih,zero_limit]

theorem one_iff (n : Nat) :
    Extra n 1 ↔ ∃ b : Nat, 2 ≤ b ∧ n+1 = 2^b := by
  rw [power_iff,one_count]
  constructor
  · rintro ⟨h,b,e⟩
    refine ⟨b,?_,e⟩
    by_cases small : b ≤ 1
    · have u : 2^b ≤ 2^1 := Nat.pow_le_pow_right (by decide) small
      omega
    · omega
  · rintro ⟨b,h,e⟩
    have u : 2^2 ≤ 2^b := Nat.pow_le_pow_right (by decide) h
    exact ⟨by omega,b,e⟩

theorem halfway (k : Nat) : Extra (2*k+1) k := by
  exact (power_iff _ _).mpr ⟨by omega,2*k,(odd_half k).1⟩

private theorem coeff_pos (n k : Nat) (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero => have : k = 0 := by omega
            subst k; decide
  | succ n ih =>
    cases k with
    | zero => simp [choose]
    | succ k => have a := ih k (by omega)
                rw [choose]; omega

private theorem strict (n i j : Nat) (h : i < j) (le : j ≤ n) :
    ways n i < ways n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [increment]
    have a := coeff_pos _ _ le
    by_cases e : i = j
    · subst i; omega
    · have := ih (by omega) (by omega)
      omega

-- Above halfway the count is strictly between consecutive powers of two.
theorem lower_half (n k : Nat) (h : Extra n k) : 2*k+1 ≤ n := by
  obtain ⟨lt,b,eq⟩ := (power_iff _ _).mp h
  let j := n-1-k
  have e := complementary k j
  rw [show k+j+1=n by unfold j; omega] at e
  have u := positive n j
  have sm : 2^b < 2^n := by omega
  have less := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp sm
  have le : 2^(b+1) ≤ 2^n := Nat.pow_le_pow_right (by decide) less
  rw [Nat.pow_succ] at le
  by_cases big : 2*k+1 ≤ n
  · exact big
  · have o := strict n j k (by unfold j; omega) (by omega)
    omega

-- Exact inversion of a fixed width for a positive swap limit.
theorem grows (n k : Nat) (h : 0 < k) : ways n k < ways (n+1) k := by
  cases k with
  | zero => omega
  | succ k =>
    have p := positive n k
    rw [show ways (n+1) (k+1) = ways n (k+1) + ways n k from rfl]
    omega

theorem quadratic (n : Nat) : 2 * ways n 2 = n*(n+1)+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show ways (n+1) 2 = ways n 2 + ways n 1 from rfl,one_count]
    grind

-- Only the final bounded integer equation is tabulated.
set_option maxHeartbeats 2000000 in
private theorem small_two :
    ∀ n : Fin 91, ∀ b : Fin 13, 2 < n.val →
      n.val*(n.val+1)+2 = 2^(b.val+1) → n.val = 5 ∨ n.val = 90 := by decide +kernel

theorem two_iff (n : Nat) : Extra n 2 ↔ n = 5 ∨ n = 90 := by
  rw [power_iff]
  have q := quadratic n
  constructor
  · rintro ⟨big,b,e⟩
    have key : n*(n+1)+2 = 2^(b+1) := by rw [Nat.pow_succ]; omega
    have le := Seven.bound n b big key
    have cap : 2^(b+1) ≤ 2^13 := Nat.pow_le_pow_right (by decide) le
    have lim : n < 91 := by
      by_cases lt : n < 91
      · exact lt
      · have ge : 91*92 ≤ n*(n+1) := Nat.mul_le_mul (by omega) (by omega)
        omega
    exact small_two ⟨n,lim⟩ ⟨b,by omega⟩ big key
  · rintro (rfl|rfl)
    · exact ⟨by decide,4,by omega⟩
    · exact ⟨by decide,12,by omega⟩

theorem cubic (n : Nat) :
    6 * ways n 3 = (n+1)*(n*(n-1)+6) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have q := quadratic n
    rw [show ways (n+1) 3 = ways n 3 + ways n 2 from rfl,Nat.succ_sub_one]
    cases n with
    | zero => rfl
    | succ n => rw [Nat.succ_sub_one] at ih; grind

private theorem four_twos (x y : Nat) (h : (x*y)%16=0) (xlo : x%16 ≠ 0) :
    y%2=0 := by
  have table : ∀ a b : Fin 16, a.val ≠ 0 → (a.val*b.val)%16=0 → b.val%2=0 := by decide
  rw [Nat.mul_mod] at h
  have key := table ⟨x%16,by omega⟩ ⟨y%16,by omega⟩ xlo h
  change y%16%2=0 at key
  omega

private theorem factor_bound (x y e : Nat) (h : x*y=3*2^e)
    (xlo : x%16 ≠ 0) : x ≤ 24 := by
  induction e generalizing y with
  | zero =>
    have le := Nat.le_of_dvd (by decide : 0 < 3) (show x ∣ 3 from ⟨y,h.symm⟩)
    omega
  | succ e ih =>
    by_cases low : e+1 ≤ 3
    · have le : 2^(e+1) ≤ 2^3 := Nat.pow_le_pow_right (by decide) low
      have pos := Nat.two_pow_pos (e+1)
      have bound := Nat.le_of_dvd (show 0 < 3*2^(e+1) by omega) (show x ∣ 3*2^(e+1) from ⟨y,h.symm⟩)
      omega
    · have even : y%2 = 0 := by
        apply four_twos x y _ xlo
        rw [h,show e+1=(e-3)+4 by omega,Nat.pow_add]
        omega
      apply ih (y/2)
      have m : x*y=x*(y/2)*2 := by rw [Nat.mul_assoc,show y/2*2=y by omega]
      rw [Nat.pow_succ] at h
      omega

set_option maxHeartbeats 1000000 in
private theorem small_three :
    ∀ n : Fin 24, ∀ b : Fin 12, 3 < n.val →
    (n.val+1)*(n.val*(n.val-1)+6)=6*2^b.val → n.val = 7 ∨ n.val = 23 := by decide +kernel

theorem three_iff (n : Nat) : Extra n 3 ↔ n = 7 ∨ n = 23 := by
  rw [power_iff]
  have c := cubic n
  constructor
  · rintro ⟨big,b,eq⟩
    have mul : (n+1)*(n*(n-1)+6) = 3*2^(b+1) := by rw [Nat.pow_succ]; omega
    have cap : n < 24 := by
      by_cases high : n+1 ≤ 24
      · omega
      · have dvd : (n+1)%16=0 := by
          by_cases s : (n+1)%16=0
          · exact s
          · have := factor_bound _ _ _ mul s
            omega
        have other : (n*(n-1)+6)%16 ≠ 0 := by
          rw [Nat.add_mod,Nat.mul_mod]
          rw [show n%16=15 by omega,show (n-1)%16=14 by omega]
          decide
        rw [Nat.mul_comm (n+1)] at mul
        have := factor_bound _ _ _ mul other
        have lower : 23*22 ≤ n*(n-1) := Nat.mul_le_mul (by omega) (by omega)
        omega
    have upper : (n+1)*(n*(n-1)+6) ≤ 24*(23*22+6) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 6)
    have be : b < 12 := by
      by_cases le : 12 ≤ b
      · have bound : 2^12 ≤ 2^b := Nat.pow_le_pow_right (by decide) le
        omega
      · omega
    exact small_three ⟨n,cap⟩ ⟨b,be⟩ big (by change (n+1)*(n*(n-1)+6)=6*2^b; omega)
  · rintro (rfl|rfl)
    · exact ⟨by decide,6,by omega⟩
    · exact ⟨by decide,11,by omega⟩

end Window.Warning

#print axioms Window.Warning.power_iff
#print axioms Window.Warning.zero_iff
#print axioms Window.Warning.one_count
#print axioms Window.Warning.one_iff
#print axioms Window.Warning.halfway
#print axioms Window.Warning.lower_half
#print axioms Window.Warning.grows
#print axioms Window.Warning.quadratic
#print axioms Window.Warning.two_iff
#print axioms Window.Warning.cubic
#print axioms Window.Warning.three_iff
