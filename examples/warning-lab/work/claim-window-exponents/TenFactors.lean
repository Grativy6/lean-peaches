import ForcedDivisors
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

def primesLeft (a : ℕ) := (Nat.primesLE 32).filter fun p => a*p∣144403552893600

theorem ten_left : ∀ i : Fin 15, 10≤(primesLeft (17+i.val)).card := by decide +kernel

theorem exact_quotient (lo : 17≤a) (hi : a≤31) :
    primesLeft a=((Nat.lcmUpto 32)/a).primeFactors := by
  have dv : a∣Nat.lcmUpto 32 :=
    Finset.dvd_lcm (f:=id) (s:=Icc 1 32) (b:=a) (mem_Icc.mpr ⟨by omega,by omega⟩)
  have mult := Nat.mul_div_cancel' dv
  have nz : (Nat.lcmUpto 32)/a≠0 := by
    intro z;rw [z,mul_zero] at mult;exact Nat.lcmUpto_ne_zero 32 mult.symm
  have sub := Nat.primeFactors_mono (Nat.div_dvd_of_dvd dv) (Nat.lcmUpto_ne_zero 32)
  rw [Nat.primeFactors_lcmUpto] at sub
  ext p
  rw [primesLeft,mem_filter,←thirty_two_period]
  constructor
  · rintro ⟨hp,h⟩
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2,(Nat.dvd_div_iff_mul_dvd dv).mpr h,nz⟩
  intro h
  exact ⟨sub h,(Nat.dvd_div_iff_mul_dvd dv).mp (Nat.mem_primeFactors.mp h).2.1⟩

theorem ten (lo : 17≤a) (hi : a≤31) (pos : 0<t)
    (eq : ways n 16=2^(a*t)) : 10≤t.primeFactors.card := by
  have dv := gap lo hi eq
  obtain ⟨s,e⟩ := dv
  have lift : a∣Nat.lcmUpto 32 :=
    Finset.dvd_lcm (f:=id) (s:=Icc 1 32) (b:=a) (mem_Icc.mpr ⟨by omega,by omega⟩)
  have divide : (Nat.lcmUpto 32)/a∣t := by
    refine ⟨s,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<a)
    rwa [←mul_assoc,Nat.mul_div_cancel' lift]
  have cost := ten_left ⟨a-17,by omega⟩
  change 10≤(primesLeft (17+(a-17))).card at cost
  rw [Nat.add_sub_of_le lo,exact_quotient lo hi] at cost
  exact cost.trans (card_le_card (Nat.primeFactors_mono divide pos.ne'))

theorem tight_for_screen :
    Observed 16 (Nat.lcmUpto 32) (Nat.lcmUpto 32) ∧
    ((Nat.lcmUpto 32)/17).primeFactors.card=10 := by
  refine ⟨visible (by rw [Nat.mod_self];exact Or.inl (by decide)),?_⟩
  rw [←exact_quotient (by decide : 17≤17) (by decide)]
  decide +kernel

theorem if_divides (hit : Extra n 16) (low : 17≤a) (high : a≤31)
    (mult : a ∣ width (size n 16 false)) :
    10 ≤ ((width (size n 16 false))/a).primeFactors.card := by
  obtain ⟨lo,b,eq⟩ := (power_iff ..).mp hit
  rw [width_eq eq] at mult ⊢
  have bp : 0<b := by
    have z := halfway_divides _ _ hit
    rw [eq] at z
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp z
    omega
  have pos : 0<b/a := Nat.pos_of_ne_zero fun z => by
    have u := Nat.mul_div_cancel' mult
    rw [z,mul_zero] at u;omega
  exact ten (n:=n) low high pos (by rwa [Nat.mul_div_cancel' mult])

end Window.Exponents
