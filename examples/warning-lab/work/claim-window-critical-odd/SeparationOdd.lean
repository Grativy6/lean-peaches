import ShortLCM

noncomputable section
namespace Window.Block
open Window.K

theorem One.strip {z : R} (h : One z) (d : ℕ) (x : R) (m : (2:R)^d∣x*z) : (2:R)^d∣x := by
  induction d with
  | zero => simp
  | succ d ih =>
    have t := ih (dvd_trans (pow_dvd_pow _ (Nat.le_succ d)) m)
    have v : (2:R)^(d+1)∣x*(z-1) := by rw [pow_succ];exact mul_dvd_mul t h
    simpa [mul_sub] using dvd_sub m v

theorem One.cancel {z : R} (h : One z) (d : ℕ) (x : R) :
    (2:R)^d∣x*z ↔ (2:R)^d∣x :=
  ⟨h.strip d x,fun a => dvd_mul_of_dvd_left a _⟩

variable {t x y : ℕ}

theorem Candidate.full (h : Candidate t x) :
    (2:R)^(2*limit t)∣(2:R)^(t+2)*sound t x := by
  have p := (cast_dvd _ _).mpr h.2.2
  rw [record _ h.1] at p
  rcases Nat.even_or_odd x with even|odd
  · have q : Odd (x/2) := by rw [Nat.odd_iff];have := h.not_four;have := Nat.even_iff.mp even;omega
    have eq : (x:R)=2*((x/2:ℕ):R) := by
      have u := Nat.even_iff.mp even
      exact_mod_cast (show x=2*(x/2) by omega)
    rw [eq,←mul_assoc,←pow_succ,mul_right_comm] at p
    exact (One.ofOdd q).strip _ _ p
  · rw [mul_right_comm] at p
    have a := (One.ofOdd odd).strip _ _ p
    rw [pow_succ _ (t+1),mul_right_comm]
    exact dvd_mul_of_dvd_left a _

theorem rate (t : ℕ) (p : 0<t) :
    (2:R)^(t+2)*2^(2*t-1) = 2^(3*t+1) := by
  rw [←pow_add]
  congr 1;omega

theorem Candidate.same_bits (pos : 0<t) (h : Candidate t x) (l : Candidate t y)
    (par : Even (x+y)) : x ≡ y [MOD 2^rangeBits t] := by
  obtain ⟨z,odd,eq⟩ := calibrated t pos x y par
  have dv := dvd_sub h.full l.full
  rw [←mul_sub,eq,←mul_assoc,←mul_assoc,
      rate t pos,←total_bits pos,pow_add,mul_assoc] at dv
  have s := (mul_dvd_mul_iff_left (pow_ne_zero (3*t+1) two_ne)).mp dv
  have a := odd.strip _ _ s
  rcases le_total x y with le|le
  · rw [Nat.modEq_iff_dvd' le,←cast_dvd,Nat.cast_sub le]
    rwa [←neg_sub,dvd_neg]
  · apply Nat.ModEq.symm
    rwa [Nat.modEq_iff_dvd' le,←cast_dvd,Nat.cast_sub le]

theorem unique_parity (lo : 3≤t) (h : Candidate t x) (l : Candidate t y)
    (par : Even (x+y)) : x=y :=
  (Candidate.same_bits (by omega) h l par).eq_of_lt_of_lt (h.size lo) (l.size lo)

end Window.Block
