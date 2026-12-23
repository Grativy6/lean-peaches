import BitBudget
namespace Window.EvenRoot
open Window.Turn Window.K Window.Warning

-- Fixed cost per allowance. Each further binary place in n gives
-- at least one more forced digit, even if the middle term vanishes.
def overhead (m : ℕ) := (size m 0+2*m).natAbs.log2+1

theorem overhead_pays (m d : ℕ) :
    size m d+2*m ≤ (2:ℤ)^(d+overhead m) := by
  have h : size m 0+2*m ≤ (2:ℤ)^(overhead m) := by
    have hi : (size m 0+2*m).natAbs < 2^(overhead m) := Nat.lt_log2_self
    have cast : ((size m 0+2*m).natAbs:ℤ) < (2:ℤ)^overhead m := by exact_mod_cast hi
    omega
  have paid := mul_le_mul_of_nonneg_left h (show (0:ℤ)≤2^d by positivity)
  rw [pow_add]
  apply le_trans _ paid
  have base : 0≤2*mass m+2*slack m+2*m := by
    have p := mass_positive m
    have r : 0≤slack m := by
      unfold slack budget
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    omega
  have p := mul_le_mul_of_nonneg_right (one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=d)) base
  unfold size
  rw [pow_zero]
  linarith

theorem at_length {n m d : ℕ} (np : 0<n) (h : d+overhead m≤n.log2) :
    size m d ≤ shift (2*m) n := by
  have p := (Nat.pow_le_pow_right (by decide : 0<2) h).trans (Nat.log2_self_le np.ne')
  exact ready_at ((overhead_pays m d).trans (by exact_mod_cast p))

-- d bits in the fractional expansion starting just after place s.
def patch (m j s d : ℕ) :=
  ∀ i<d, (word m j (s+d)).testBit i=signBit m

theorem appears {m n b d : ℕ} (pos : 0<m) (np : 0<n)
    (hit : ways n (2*m)=2^b) (h : d+overhead m ≤ n.log2) :
    patch m (b%2) (b/2) d := by
  have e := hit
  rw [←Nat.mod_add_div b 2] at e
  have u := low_word pos e (at_length np h)
  rw [split_word] at u
  exact fun _ lt => last_digits _ u lt

theorem growing {m n b : ℕ} (pos : 0<m) (np : 0<n) (hit : ways n (2*m)=2^b)
    (late : overhead m≤n.log2) :
    ∃ j s d, j<2 ∧ b=j+2*s ∧ d+overhead m=n.log2 ∧
      s≤m*(d+overhead m+1) ∧ ¬Perfect m j ∧ patch m j s d := by
  have bound : b/2≤m*(n.log2+1) := exponent_room hit Nat.lt_log2_self
  let d := n.log2-overhead m
  have paid : d+overhead m=n.log2 := Nat.sub_add_cancel late
  refine ⟨b%2,b/2,d,by omega,(Nat.mod_add_div b 2).symm,paid,by rw [paid];exact bound,
    ?_,appears pos np hit paid.le⟩
  rw [←Nat.mod_add_div b 2] at hit
  exact imperfect pos hit (at_length np paid.le)

-- The ratio test needs to exclude only runs long enough relative
-- to their starting place, not arbitrarily late short repetitions.
def TooLong (m d₀ : ℕ) :=
  ∃ j s d, j<2 ∧ d₀ ≤ d ∧ s ≤ m*(d+overhead m+1) ∧ ¬Perfect m j ∧ patch m j s d

theorem stop_if {m d₀ : ℕ} (pos : 0<m)
    (cut : ¬TooLong m d₀) (n : ℕ) (hit : Extra n (2*m)) :
    n < 2^(d₀+overhead m) := by
  obtain ⟨nk,b,e⟩ := (power_iff _ _).mp hit
  have np : 0<n := by omega
  apply (Nat.log2_lt np.ne').mp
  by_contra! late
  obtain ⟨j,s,d,jl,_,pay,f,a⟩ := growing pos np e (by omega)
  exact cut ⟨j,s,d,jl,by omega,f,a⟩

end Window.EvenRoot
