import CheckGrid
namespace Window.Scale
open Finset Window.EvenRoot Window.Turn

def common (m : ℕ) := (range (m+1)).gcd (fun n => (row m n).natAbs)

theorem fixed_divisor (m g : ℕ) :
    g ∣ common m ↔ ∀ n, (g:ℤ) ∣ row m n := by
  rw [common,Finset.dvd_gcd_iff]
  have h := row_iff m g 0
  simp only [sub_zero,Int.natCast_dvd] at h
  simp only [mem_range,Nat.lt_succ_iff,Int.natCast_dvd]
  exact h.symm

theorem some_value (m : ℕ) : ∃ n, row m n≠0 := by
  by_cases pos : 0<m
  · let n := (mass m).natAbs+2*m
    have a : 2*mass m≤shift (2*m) n := by
      unfold n shift
      push_cast
      have := le_abs_self (mass m)
      omega
    have u := mass_positive m
    have h := main_term pos (by omega : 1≤shift (2*m) n) a
    exact ⟨n,((pow_pos (by omega : 0<shift (2*m) n) m).trans_le h).ne'⟩
  rw [show m=0 by omega]
  exact ⟨0,by decide +kernel⟩

theorem common_pos (m : ℕ) : 0<common m := by
  obtain ⟨n,h⟩ := some_value m
  have r := (fixed_divisor m (common m)).mp (dvd_refl _) n
  by_contra! l
  rw [show common m=0 by omega,Nat.cast_zero,zero_dvd_iff] at r
  exact h r

def credit (m : ℕ) := (common m).factorization 2

theorem credit_iff (m t : ℕ) :
    t≤credit m ↔ ∀ n, (2:ℤ)^t ∣ row m n := by
  rw [credit,←Nat.prime_two.pow_dvd_iff_le_factorization (common_pos m).ne',fixed_divisor]
  simp

theorem credit_at (m n : ℕ) :
    (2:ℤ)^credit m ∣ H m (shift (2*m) n) := (credit_iff _ _).mp le_rfl n

theorem no_more (m : ℕ) : ∃ n≤m, ¬(2:ℤ)^(credit m+1) ∣ row m n := by
  by_contra! all
  have h := (row_iff m (2^(credit m+1)) 0).mpr (by simpa using all)
  simp only [sub_zero] at h
  have := (credit_iff _ _).mpr h
  omega

theorem credit_exact {m t : ℕ} (u : Uniform m t) : credit m=t := by
  apply Nat.le_antisymm
  · by_contra! too_high
    exact (exact_grid u 0).2 ((credit_iff m (t+1)).mp too_high 0)
  · exact (credit_iff m t).mpr fun n => (exact_grid u n).1

theorem guaranteed {m : ℕ} (p : 0<m) : gain m≤credit m :=
  (credit_iff m _).mpr (on_grid p)

theorem sharp_odd {m : ℕ} (o : m%2=1) : credit m=2*m-bits m := by
  rw [credit_exact (uniform_odd o),free,tax,ite_eq_right (by omega)]

theorem common_table : common 8=7516192768 ∧ common 9=165888 ∧ common 10=3355443200 := by
  decide +kernel

end Window.Scale
