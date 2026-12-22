import Exclusion
import Warnings

namespace Window.Warning
open Window.K

-- This is the existing message count itself, with no code-existence assumption.
theorem quartic (n : ℕ) : 24 * (ways n 4 : ℤ) = Four.f (n:ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := cubic n
    have aux : n*(n-1)+n=n*n := by cases n <;> simp; ring
    have h' : 6*ways n 3+(n+1)*n=(n+1)*(n*n+6) := by
      rw [h,← Nat.mul_add]
      congr 1
      omega
    have c := congrArg (fun x : ℕ => (x:ℤ)) h'
    push_cast at c
    rw [show ways (n+1) 4 = ways n 4 + ways n 3 from rfl]
    push_cast
    unfold Four.f at *
    linear_combination ih + 4*c

private theorem low_bound (n e : ℕ) (h : Four.f (n:ℤ) = 3 * 2^e) (le : e < 29) :
    n < 200 := by
  have up : (2:ℤ)^e ≤ 2^28 := pow_le_pow_right₀ (by norm_num) (by omega)
  by_contra! hn
  have ge : 200 ≤ (n:ℤ) := by exact_mod_cast hn
  have u : 39800 ≤ (n:ℤ)*(n-1) := by nlinarith
  have v : (39800:ℤ)^2 ≤ ((n:ℤ)*(n-1))^2 := pow_le_pow_left₀ (by norm_num) u 2
  unfold Four.f at h
  nlinarith [sq_nonneg (n:ℤ)]

-- A single integer test per row suffices: the exponent of a power of two
-- equals the integer base-two logarithm of that power.
set_option maxHeartbeats 2000000 in
private theorem low_table :
    ∀ n : Fin 200, 4 < n.val →
      Four.f (n.val:ℤ) = 3*2^((Four.f (n.val:ℤ) / 3).toNat.log2) → n.val=9 := by
  decide +kernel

theorem only_nine (n e : ℕ) (hn : 4 < n)
    (h : Four.f (n:ℤ) = 3*2^e) : n = 9 := by
  by_cases hi : 29 ≤ e
  · exact False.elim (Four.high_impossible n e hi h)
  · have lo := low_bound n e h (by omega)
    apply low_table ⟨n,lo⟩ hn
    change Four.f (n:ℤ) = 3*2^((Four.f (n:ℤ)/3).toNat.log2)
    rw [h,Int.mul_ediv_cancel_left _ (by decide)]
    have p : ((2:ℤ)^e).toNat = 2^e := by
      rw [show (2:ℤ)^e = ((2^e:ℕ):ℤ) by push_cast; rfl,Int.toNat_natCast]
    rw [p,Nat.log2_two_pow]

theorem four_iff (n : ℕ) : Extra n 4 ↔ n = 9 := by
  constructor
  · intro more
    obtain ⟨hn,b,eq⟩ := (power_iff n 4).mp more
    apply only_nine n (b+3) hn
    rw [← quartic,eq,pow_add]
    push_cast
    ring
  · rintro rfl
    exact halfway 4

#print axioms quartic
#print axioms only_nine
#print axioms four_iff
end Window.Warning
