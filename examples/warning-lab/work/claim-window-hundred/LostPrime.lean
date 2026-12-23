import AtHundred
noncomputable section
namespace Window.Hundred
open Window.K Window.Warning Window.Exponents Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- The largest power of p at most N, used when p is a prime up to N. -/
def highest (N p : ℕ) := p^(Nat.log p N)

theorem required (hp : p.Prime) : highest N p ∣ Nat.lcmUpto N := by
  rw [highest, hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _),
    Nat.factorization_lcmUpto _ hp]

theorem next_too_big (hp : p.Prime) (above : p≤q) : N < highest N p * q := by
  have large := Nat.lt_pow_succ_log_self hp.one_lt N
  rw [pow_succ] at large
  exact large.trans_le (Nat.mul_le_mul_left _ above)

/-- If q is missing in t, the removed multiplier supplied every required copy of q. -/
theorem missing (hp : p.Prime) (dv : Nat.lcmUpto N ∣ a*t) (miss : ¬p∣t) :
    highest N p ∣ a :=
  ((hp.coprime_iff_not_dvd.mpr miss).pow_left _).dvd_of_dvd_mul_right
    ((required hp).trans dv)

theorem clash (pos : 0<a) (le : a≤N) (dv : Nat.lcmUpto N ∣ a*t)
    (hp : p.Prime) (hq : q.Prime) (small : q≤N) (lt : p<q) (left : ¬p∣t)
    (right : ¬q∣t) : False := by
  have qdiv : q ∣ Nat.lcmUpto N :=
    Finset.dvd_lcm (s:=Icc 1 N) (f:=id) (b:=q) (mem_Icc.mpr ⟨hq.one_lt.le,small⟩)
  have qpart := (hq.coprime_iff_not_dvd.mpr right).dvd_of_dvd_mul_right (qdiv.trans dv)
  have cop : Nat.Coprime (highest N p) q :=
    ((Nat.coprime_primes hp hq).mpr lt.ne).pow_left _
  have both := cop.mul_dvd_of_dvd_of_dvd (missing hp dv left) qpart
  exact (next_too_big (N:=N) hp lt.le).not_ge ((Nat.le_of_dvd pos both).trans le)

theorem lost_at_most_one (pos : 0<a) (le : a≤N) (dv : Nat.lcmUpto N ∣ a*t) :
    ((Nat.primesLE N).filter (fun p => ¬p∣t)).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨h,miss⟩ := mem_filter.mp hp
  obtain ⟨j,miss2⟩ := mem_filter.mp hq
  obtain ⟨ls,pr⟩ := Nat.mem_primesLE.mp h
  obtain ⟨rs,qr⟩ := Nat.mem_primesLE.mp j
  rcases lt_trichotomy p q with l|e|g
  · exact (clash pos le dv pr qr rs l miss miss2).elim
  · exact e
  exact (clash pos le dv qr pr ls g miss2 miss).elim

theorem left_over (pos : 0<a) (le : a≤N) (pt : 0<t)
    (dv : Nat.lcmUpto N ∣ a*t) :
    (Nat.primesLE N).card ≤ t.primeFactors.card+1 := by
  have y : (Nat.primesLE N).filter (fun p => p∣t) ⊆ t.primeFactors := by
    intro p h
    obtain ⟨f,g⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp f).2,g,pt.ne'⟩
  rw [←card_filter_add_card_filter_not (s:=Nat.primesLE N) (fun p => p∣t)]
  exact Nat.add_le_add (card_le_card y) (lost_at_most_one pos le dv)

theorem force_index (lo : 17≤a) (hi : a≤N) (off : a≠32)
    (proof : Tight (Nat.lcmUpto N)) (eq : ways n 16=2^(a*t)) :
    Nat.lcmUpto N∣a*t := by
  have da : a∣Nat.lcmUpto N := Finset.dvd_lcm (s:=Icc 1 N) (f:=id) (b:=a)
    (mem_Icc.mpr ⟨by omega,hi⟩)
  have skip : ¬a∣32 := by
    rintro ⟨z,e⟩
    rcases (by omega : z=0 ∨ z=1 ∨ 2≤z) with rfl|rfl|big
    · omega
    · omega
    have := Nat.mul_le_mul lo big;omega
  exact forces proof da lo skip eq (dvd_mul_right a t)

theorem family_bound (lo : 17≤a) (hi : a≤N) (off : a≠32)
    (proof : Tight (Nat.lcmUpto N)) (pt : 0<t) (eq : ways n 16=2^(a*t)) :
    (Nat.primesLE N).card≤t.primeFactors.card+1 :=
  left_over (by omega) hi pt (force_index lo hi off proof eq)

end Window.Hundred
