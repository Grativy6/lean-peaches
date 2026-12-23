import Consecutive
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- The part removed when reducing the exponent from a*p^e to a. -/
def part (a p e : ℕ) := ∑ i∈range (p^e), ((2:ℕ)^a)^i

theorem product_eq (a p e : ℕ) :
    (2^a-1)*part a p e = 2^(a*p^e)-1 := by
  rw [part,mul_comm,geom_sum_mul_of_one_le (Nat.two_pow_pos _),pow_mul]

theorem positive (hp : p.Prime) (a e : ℕ) : 0<part a p e := by
  apply sum_pos (fun _ _ => pow_pos (Nat.two_pow_pos _) _)
  exact nonempty_range_iff.mpr (pow_pos hp.pos e).ne'

theorem separate (hp : p.Prime) (safe : ¬p∣2^a-1)
    (hq : q.Prime) (div : q∣part a p e) : ¬q∣2^a-1 := by
  intro also
  have u : (2 : ZMod q)^a=1 := pow_returns also
  have bad := (ZMod.natCast_eq_zero_iff ..).mpr div
  rw [part,Nat.cast_sum] at bad
  simp only [Nat.cast_pow,Nat.cast_ofNat,u,one_pow,sum_const,card_range,
    nsmul_eq_mul,mul_one] at bad
  have y : q∣p^e := (ZMod.natCast_eq_zero_iff ..).mp (by rwa [Nat.cast_pow])
  rcases (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow y) with one|rfl
  · exact hq.ne_one one
  exact safe also

theorem prime_factor (hp : p.Prime) (safe : ¬p∣2^a-1)
    (hq : q.Prime) (div : q∣part a p e) : q ≡ 1 [MOD p] := by
  let : Fact q.Prime := ⟨hq⟩
  have h := pow_returns (div.trans ((dvd_mul_left ..).trans (dvd_of_eq (product_eq a p e))))
  have ap : a≠0 := by rintro rfl;exact safe (dvd_zero _)
  have nz : (2:ZMod q)≠0 := by
    intro z
    rw [z,zero_pow (Nat.mul_ne_zero ap (pow_pos hp.pos _).ne')] at h
    exact zero_ne_one h
  have d := orderOf_dvd_iff_pow_eq_one.mpr h
  have req : p∣orderOf (2:ZMod q) := by
    by_contra nop
    have old : orderOf (2:ZMod q)∣a :=
      (hp.coprime_pow_of_not_dvd nop).dvd_of_dvd_mul_right d
    have w : 2^a ≡ 1 [MOD q] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      exact orderOf_dvd_iff_pow_eq_one.mp old
    exact separate hp safe hq div ((Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mp w.symm)
  exact ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr
    (req.trans (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nz)))).symm

theorem same (hp : p.Prime) (safe : ¬p∣2^a-1)
    (div : x∣part a p e) : x ≡ 1 [MOD p] := by
  induction x using Nat.recOnMul with
  | zero => exact ((positive hp a e).ne' (zero_dvd_iff.mp div)).elim
  | one => rfl
  | prime q hq => exact prime_factor hp safe hq div
  | mul u v hu hv =>
    simpa only [one_mul] using (hu ((dvd_mul_right ..).trans div)).mul
      (hv ((dvd_mul_left ..).trans div))

theorem remainder (hp : p.Prime) (a e : ℕ) :
    2^(a*p^e) ≡ 2^a [MOD p] := by
  rw [mul_comm,pow_mul]
  exact (Stem.starts (show Stem p (p^e) from ⟨hp,e,rfl⟩)).pow a

theorem free_of (hp : p.Prime) (safe : ¬p∣2^a-1) (div : x∣part a p e)
    (lo : 0<m) (small : m≤p) : x.Coprime m := by
  apply Nat.coprime_of_dvd
  intro q hq dq dm
  have h := prime_factor hp safe hq (dq.trans div)
  have high := h.symm.add_le_of_lt hq.one_lt
  have := (Nat.le_of_dvd lo dm).trans small
  omega

end Window.Cofactor
