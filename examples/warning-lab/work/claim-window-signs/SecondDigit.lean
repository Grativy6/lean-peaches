import SevenCases
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

variable {q v x z : ℕ}

/-- Separate the very first turn of the prime-power exponent. -/
def laterPart (p a : ℕ) := ∑ j∈range (p^a), ((2:ℕ)^p)^j

theorem separate (p a : ℕ) :
    (2^p-1)*laterPart p a = (2:ℕ)^(p^(a+1))-1 := by
  rw [laterPart,mul_comm,geom_sum_mul_of_one_le (Nat.two_pow_pos _),←pow_mul,pow_succ']

theorem absent (hp : p.Prime) (hq : q.Prime) (div : q∣laterPart p a) :
    ¬q∣(2:ℕ)^p-1 := by
  intro also
  have ring : (2:ZMod q)^p=1 := pow_returns also
  have bad := (ZMod.natCast_eq_zero_iff ..).mpr div
  rw [laterPart,Nat.cast_sum] at bad
  simp only [Nat.cast_pow,Nat.cast_ofNat,ring,one_pow,sum_const,card_range,
    nsmul_eq_mul,mul_one] at bad
  have y : q∣p^a := (ZMod.natCast_eq_zero_iff ..).mp (by rwa [Nat.cast_pow])
  have z := to_prime hq hp (hq.dvd_of_dvd_pow y)
  subst q
  have e : 2^p ≡ 1 [MOD p] := (Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mpr also |>.symm
  have z := ((frobenius hp).symm.trans e)
  exact hp.not_dvd_one ((Nat.modEq_iff_dvd' (by decide : 1≤2)).mp z.symm)

theorem first_two (hp : p.Prime) (hq : q.Prime) (div : q∣laterPart p a) :
    q ≡ 1 [MOD p^2] := by
  let : Fact q.Prime := ⟨hq⟩
  have full := dvd_trans div ((dvd_mul_left (laterPart p a) (2^p-1)).trans (dvd_of_eq (separate p a)))
  have give := pow_returns full
  have nz : (2:ZMod q)≠0 := by
    intro bad
    rw [bad,zero_pow (pow_pos hp.pos _).ne'] at give
    exact zero_ne_one give
  obtain ⟨k,le,e⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_iff_pow_eq_one.mpr give)
  have lower : 2≤k := by
    by_contra! lt
    have v : orderOf (2:ZMod q)∣p := by
      rw [e];exact (pow_dvd_pow p (by omega : k≤1)).trans (dvd_of_eq (pow_one _))
    have power := orderOf_dvd_iff_pow_eq_one.mp v
    have ret : 2^p ≡ 1 [MOD q] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      exact power
    exact absent hp hq div ((Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mp ret.symm)
  have claim := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nz)
  rw [e] at claim
  exact ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr ((pow_dvd_pow p lower).trans claim)).symm

theorem lift_divisor (hp : p.Prime) (div : v∣laterPart p a) :
    v ≡ 1 [MOD p^2] := by
  induction v using Nat.recOnMul with
  | zero =>
    have pos := Nat.one_lt_pow (pow_pos hp.pos (a+1)).ne' (by decide : 1<(2:ℕ))
    rw [zero_dvd_iff] at div
    have eq := separate p a
    rw [div,mul_zero] at eq;omega
  | one => rfl
  | prime q hq => exact first_two hp hq div
  | mul x y hx hy =>
    simpa only [one_mul] using (hx ((dvd_mul_right ..).trans div)).mul
      (hy ((dvd_mul_left ..).trans div))

theorem cut (hp : p.Prime) (div : x∣2^(p^(a+1))-1) :
    ∃ u, u∣2^p-1 ∧ x ≡ u [MOD p^2] := by
  rw [←separate] at div
  obtain ⟨u,v,d,f,rfl⟩ := Nat.dvd_mul.mp div
  exact ⟨u,d,by simpa only [mul_one] using (lift_divisor hp f).mul_left u⟩

theorem power_step (hp : p.Prime) (a : ℕ) :
    2^(p^(a+1)) ≡ 2^p [MOD p^2] := by
  have e := (lift_divisor (a:=a) hp (dvd_refl _)).mul_left (2^p-1)
  rw [separate,mul_one] at e
  simpa only [Nat.sub_add_cancel (Nat.two_pow_pos _)] using e.add_right 1

end Window.Signs
