import ClockPeriod
namespace Window.Periods
open Window.K Window.Warning Finset
variable {m k p D n : ℕ}

theorem voice_pos (hd : 0<D) (k : ℕ) : 0<voice k D :=
  Nat.div_gcd_pos_of_pos_left _ hd

theorem voice_at (hd : 0<D) (k : ℕ) (hp : p.Prime) :
    (voice k D).factorization p = D.factorization p-p.log k := by
  rw [voice,Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hd.ne' (Nat.lcmUpto_ne_zero _),Finsupp.tsub_apply,
    Finsupp.inf_apply,Nat.factorization_lcmUpto _ hp]
  omega

theorem at_shift (hk : 0<k) (D m : ℕ) :
    period m k∣D ↔ m∣voice k D := by
  by_cases z : D=0
  · subst D;simp [voice]
  have hd : 0<D := by omega
  by_cases zero : m=0
  · subst m;simp [period,hk.ne',z,(voice_pos hd k).ne']
  rw [period_dvd (by omega) hk hd,
    ←Nat.factorization_le_iff_dvd zero (voice_pos hd k).ne']
  constructor
  · intro c p
    by_cases hp : p.Prime
    · rw [voice_at hd _ hp]
      by_cases a : p∣m
      · have := c _ hp a
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd a];exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp];exact Nat.zero_le _
  · intro g p hp a
    have t := g p
    rw [voice_at hd _ hp] at t
    have := hp.factorization_pos_of_dvd zero a
    omega

def gap (n k D : ℕ) := ways (n+D) k-ways n k

theorem reads : Agree m k D n ↔ m∣gap n k D := by
  rw [Agree,Nat.ModEq.comm]
  exact Nat.modEq_iff_dvd' (ways_mono_runs _ _ _ (Nat.le_add_right _ _))

def shared (n k D : ℕ) := (range k).gcd (fun i => gap (n+i) k D)

theorem block_gcd (hk : 0<k) (n D : ℕ) : shared n k D=voice k D := by
  have eq (m : ℕ) : m∣shared n k D ↔ m∣voice k D := by
    rw [shared,Finset.dvd_gcd_iff,←at_shift hk,←window _ _ _ n]
    simp only [Run,mem_range,reads]
  exact Nat.dvd_antisymm ((eq _).mp (dvd_refl _)) ((eq _).mpr (dvd_refl _))

theorem any_row (hk : 0<k) (n D : ℕ) : voice k D∣gap n k D :=
  reads.mp ((exact_tail _ _ _ n).mpr ((at_shift hk _ _).mpr (dvd_refl _)) n le_rfl)

theorem scale_iff (hk : 0<k) (hd : 0<D) (n C : ℕ) :
    (∀ i<k, D∣C*gap (n+i) k D) ↔ D.gcd (Nat.lcmUpto k) ∣ C := by
  let g := D.gcd (Nat.lcmUpto k)
  have e : g*voice k D=D := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have q : D∣C*shared n k D ↔ g∣C := by
    rw [block_gcd hk]
    exact ⟨fun h => (Nat.mul_dvd_mul_iff_right (voice_pos hd k)).mp (by rwa [e]),
      fun h => by simpa only [e] using Nat.mul_dvd_mul_right h (voice k D)⟩
  rw [←q,shared,←show (range k).gcd (fun i => C*gap (n+i) k D)=C*(range k).gcd (fun i => gap (n+i) k D) by rw [Finset.gcd_mul_left];simp]
  simp only [Finset.dvd_gcd_iff,mem_range]

end Window.Periods
