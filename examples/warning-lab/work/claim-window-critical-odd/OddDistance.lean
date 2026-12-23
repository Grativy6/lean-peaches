import HalfSector

noncomputable section
namespace Window.Block
open Window.K Window.Warning

variable {t x n : ℕ}

theorem room_first (lo : 2≤t) : 3*t < limit t := by
  induction t,lo using Nat.le_induction with
  | base => decide
  | succ t big ih => rw [limit_next];omega

theorem step_factor (t : ℕ) (p : 0<t) :
    (2:R)^(t+1)*2^(2*t-1) = 2^(3*t) := by
  rw [←pow_add]
  congr 1;omega

theorem first_value (t : ℕ) :
    (2:R)^(t+1)*sound t 1=2^limit t := by
  have r := record t (by decide : 0<1)
  have e : position t 1=limit t := by rw [position,mul_one,limit]
  rw [e,saturated _ _ le_rfl,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,mul_one] at r
  exact r.symm

theorem first_compare (p : 0<t) (odd : Odd x) :
    ∃ z : R, One z ∧ (ways (position t x) (limit t):R) =
      (x:R)*(2^limit t + 2^(3*t)*((x:R)-1)*z) := by
  have even : Even (x+1) := by rw [Nat.even_iff];have := Nat.odd_iff.mp odd;omega
  obtain ⟨z,hz,m⟩ := calibrated t p _ _ even
  rw [Nat.cast_one] at m
  refine ⟨z,hz,?_⟩
  rw [record t odd.pos,eq_add_of_sub_eq m,←first_value,←step_factor t p]
  ring

theorem exact_cancel {a : ℕ} {u z : R} (low : (2:R)^(a+1)∣2^a+u*z) (one : One z) :
    (2:R)^a∣u ∧ ¬(2:R)^(a+1)∣u := by
  constructor
  · have cut : (2:R)^a∣u*z := by
      have e := dvd_trans (pow_dvd_pow (2:R) (Nat.le_succ a)) low
      simpa using dvd_sub e (dvd_refl ((2:R)^a))
    exact one.strip _ _ cut
  · intro high
    have drop := dvd_sub low (dvd_mul_of_dvd_left high z)
    rw [add_sub_cancel_right,pow_succ] at drop
    have ne : ¬(2:R)∣1 := (show One (1:R) from by unfold One;simp).nodiv
    apply ne
    apply (mul_dvd_mul_iff_left (pow_ne_zero a two_ne)).mp
    rwa [mul_one]

def separation (t : ℕ) := limit t - 3*t

theorem Candidate.odd_price (h : Candidate t x) (lo : 2≤t) (odd : Odd x) :
    HasDepth (x-1) (separation t) := by
  obtain ⟨z,hz,f⟩ := first_compare (by omega : 0<t) odd
  have a := (cast_dvd _ _).mpr h.2.2
  rw [f] at a
  have le := room_first lo
  have eq : 3*t+separation t=limit t := Nat.add_sub_of_le le.le
  have p : (2:R)^(limit t+1)∣(2:R)^limit t+2^(3*t)*((x:R)-1)*z := by
    have m := (One.ofOdd odd).strip _ _ (by rw [mul_comm _ (x:R)];exact a :
      (2:R)^(2*limit t)∣((2:R)^limit t+2^(3*t)*((x:R)-1)*z)*x)
    exact dvd_trans (pow_dvd_pow _ (by omega)) m
  rw [←eq,add_assoc,pow_add,pow_add (2:R) (3*t) (separation t),mul_assoc _ ((x:R)-1),←mul_add] at p
  have u := exact_cancel ((mul_dvd_mul_iff_left (pow_ne_zero (3*t) two_ne)).mp p) hz
  have diff : ((x-1:ℕ):R)=x-1 := by rw [Nat.cast_sub odd.pos,Nat.cast_one]
  rwa [HasDepth,←cast_dvd,←cast_dvd,diff]

theorem Candidate.odd_large (h : Candidate t x) (lo : 2≤t) (odd : Odd x) :
    2^separation t < x := by
  have a := h.odd_price lo odd
  have p : x-1≠0 := by intro e;exact a.2 (e.symm ▸ dvd_zero _)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero p) a.1
  omega

end Window.Block
