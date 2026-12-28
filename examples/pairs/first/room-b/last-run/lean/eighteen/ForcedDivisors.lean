import LargeAddress
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- An exponent carrying an inadmissible divisor must use the zero class. -/
theorem forces (good : Tight m) (d : a∣m) (large : 16<a) (skip : ¬a∣32)
    (eq : ways n 16=2^b) (dv : a∣b) : m∣b := by
  have drop := (Nat.dvd_mod_iff d).mpr dv
  rcases actual good eq with le|e
  · apply Nat.dvd_of_mod_eq_zero
    by_contra w
    exact large.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero w) drop).trans le)
  exact (skip (e ▸ drop)).elim

theorem hit_dichotomy (good : Tight m) (eq : ways n 16=2^b) :
    m∣b ∨ (b.gcd m≤16 ∨ b.gcd m∣32) := by
  by_cases ok : b.gcd m≤16 ∨ b.gcd m∣32
  · exact Or.inr ok
  push Not at ok
  exact Or.inl (forces good (Nat.gcd_dvd_right ..) ok.1 ok.2 eq (Nat.gcd_dvd_left ..))

theorem gap (low : 17≤a) (high : a≤31) (eq : ways n 16=2^(a*t)) :
    Nat.lcmUpto 32∣a*t := by
  have sp : a∣Nat.lcmUpto 32 :=
    Finset.dvd_lcm (f:=id) (s:=Icc 1 32) (b:=a) (mem_Icc.mpr ⟨by omega,by omega⟩)
  have skip : ¬a∣32 := by
    rintro ⟨d,ed⟩
    rcases (by omega : d=0 ∨ d=1 ∨ 2≤d) with rfl|rfl|big
    · omega
    · omega
    have := Nat.mul_le_mul low big
    omega
  exact forces full sp low skip eq (dvd_mul_right ..)

theorem all_prime_powers (hp : p.Prime) (hm : m≠0) (d : p^e∣Nat.lcmUpto m) :
    p^e≤m := by
  have power := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero m)).mp d
  rw [Nat.factorization_lcmUpto m hp] at power
  exact (Nat.pow_le_pow_right hp.pos power).trans (Nat.pow_log_le_self _ hm)

theorem leftover (hp : p.Prime) (hm : m≠0) (ha : 0<a) (d : Nat.lcmUpto m∣a*p^e) :
    Nat.lcmUpto m≤a*m := by
  let w := Nat.lcmUpto m
  have div : w ∣ a*w.gcd (p^e) := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) d
  obtain ⟨i,_,h⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right w (p^e))
  have z := Nat.gcd_dvd_left w (p^e)
  rw [h] at z div
  have bound := all_prime_powers hp hm z
  exact (Nat.le_of_dvd (Nat.mul_pos ha (pow_pos hp.pos _)) div).trans
    (Nat.mul_le_mul_left _ bound)

theorem far_cofactor (hp : p.Prime) (small : a∣Nat.lcmUpto 32) (hi : 16<a)
    (off : a≠32) (eq : ways n 16=2^(a*p^e)) : 4512611027925≤a := by
  have skip : ¬a∣32 := by
    intro dvd
    have top := Nat.le_of_dvd (by decide) dvd
    have : a≤31 := by omega
    obtain ⟨d,h⟩ := dvd
    by_cases low : d≤1
    · rcases (by omega : d=0 ∨ d=1) with rfl|rfl <;> omega
    have := Nat.mul_le_mul hi (show 2≤d by omega)
    omega
  have x := leftover (e:=e) hp (by decide : 32≠0) (by omega : 0<a)
    (forces full small hi skip eq (dvd_mul_right ..))
  rw [thirty_two_period] at x
  omega

theorem missing_band (hp : p.Prime) (lo : 17≤a) (hi : a≤31) (n e : ℕ) :
    (∑ j∈range 17,n.choose j) ≠ 2^(a*p^e) := by
  intro h
  have dv := gap (n:=n) lo hi ((Window.Center.standard_count n 16).trans h)
  have bound := leftover hp (by decide : 32≠0) (by omega : 0<a) dv
  rw [thirty_two_period] at bound
  omega

end Window.Exponents
