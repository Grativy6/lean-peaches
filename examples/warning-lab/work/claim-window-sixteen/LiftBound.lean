import Gap

/- A certificate for a complete power-of-two column, one ending per
   branch. A larger bound on the count forces a larger bound on the
   next possible run. No primality or field calculation enters. -/
namespace Window.Warning.Lift
open Window.K

def Valid (m b low : Nat) (T : Fin (2^m) → Nat) : Prop :=
  ∀ i, T i % 2^m = i.val ∧ T i < 2^(m+b) ∧ low ≤ T i ∧
       (along (T i) (2^m)).2 % 2^b = 0

instance (m b low : Nat) (T : Fin (2^m) → Nat) : Decidable (Valid m b low T) := by
  unfold Valid
  infer_instance

def branch (m n : Nat) : Fin (2^m) := ⟨n%2^m,Nat.mod_lt _ (Nat.two_pow_pos m)⟩

theorem certificate_iff (m b low : Nat) (T : Fin (2^m) → Nat)
    (valid : Valid m b low T) (n : Nat) :
    2^b ∣ ways n (2^m) ↔ n%2^(m+b) = T (branch m n) := by
  obtain ⟨r,rng,_,z⟩ := valid (branch m n)
  rw [along_exact] at z
  change ways (T (branch m n)) (2^m) % 2^b = 0 at z
  have e := compare m b n (T (branch m n)) r.symm
  rw [Nat.dvd_iff_mod_eq_zero,← z,e,Nat.mod_eq_of_lt rng]

theorem advance (m b low n : Nat) (T : Fin (2^m) → Nat)
    (valid : Valid m b low T) (dvd : 2^b ∣ ways n (2^m)) : low ≤ n := by
  have lb := (valid (branch m n)).2.2.1
  rw [← (certificate_iff _ _ _ _ valid n).mp dvd] at lb
  exact Nat.le_trans lb (Nat.mod_le _ _)

theorem grow (m n low bits : Nat) (hit : Extra n (2^m)) (lo : low ≤ n)
    (ample : 2^bits ≤ (along low (2^m)).2) : 2^bits ∣ ways n (2^m) := by
  obtain ⟨_,b,h⟩ := (power_iff _ _).mp hit
  rw [along_exact] at ample
  have bound := Nat.le_trans ample (ways_mono_runs _ _ _ lo)
  rw [h] at bound ⊢
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound)

theorem later_hit (m n : Nat) (paid : Extra n (2^m)) (other : n ≠ 2*2^m+1) :
    2^(2*2^m+1) ∣ ways n (2^m) :=
  later_power n _ _ _ (Nat.two_pow_pos _) (Nat.lt_of_le_of_ne
    (lower_half _ _ paid) (Ne.symm other)) (odd_half _).1 paid

-- A fixed point of this process is an actual power of two.
-- Rounding up to a strictly larger power removes an entire interval.
def ceiling (s : Nat) := 2^(Window.K.width s)

theorem fixed_iff (n k : Nat) (hk : k < n) :
    ceiling (ways n k) = ways n k ↔ Extra n k := by
  rw [power_iff]
  constructor
  · exact fun e => ⟨hk,_,e.symm⟩
  · rintro ⟨_,j,eq⟩
    have upper := (width_iff (ways n k) j).mpr (Nat.le_of_eq eq)
    have lower := (width_iff (ways n k) (width (ways n k))).mp (Nat.le_refl _)
    exact Nat.le_antisymm (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) upper) (Nat.le_of_eq eq.symm)) lower

end Window.Warning.Lift
