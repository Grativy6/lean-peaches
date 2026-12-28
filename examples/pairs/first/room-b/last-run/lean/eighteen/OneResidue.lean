import TwoAnchors
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

theorem pow_returns (dv : p ∣ 2^b-1) :
    (2 : ZMod p)^b = 1 := by
  have h := ((Nat.modEq_iff_dvd' (show 1≤(2:ℕ)^b from Nat.two_pow_pos _)).mpr dv).symm
  simpa using (ZMod.natCast_eq_natCast_iff ..).mpr h

def Stem (p b : ℕ) := p.Prime ∧ ∃ a : ℕ, b=p^a

theorem by_itself (h : p.Prime) : Stem p p := ⟨h,1,(pow_one p).symm⟩

theorem Stem.positive (h : Stem p b) : 0<b := by
  obtain ⟨hp,a,rfl⟩ := h
  exact pow_pos hp.pos _

theorem Stem.odd (h : Stem p b) (big : 2<p) : b%2=1 := by
  obtain ⟨hp,a,rfl⟩ := h
  exact Nat.odd_iff.mp ((Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))).pow)

theorem prime_returns (hp : p.Prime) (hb : Stem r b) (dv : p∣2^b-1) :
    p ≡ 1 [MOD r] := by
  let : Fact p.Prime := ⟨hp⟩
  have pow := pow_returns dv
  have ne : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow hb.positive.ne'] at pow
    exact zero_ne_one pow
  have top : r∣orderOf (2 : ZMod p) := by
    obtain ⟨hr,a,rfl⟩ := hb
    obtain ⟨i,_,eq⟩ := (Nat.dvd_prime_pow hr).mp (orderOf_dvd_iff_pow_eq_one.mpr pow)
    by_cases zero : i=0
    · rw [zero,pow_zero] at eq
      have bad := pow_orderOf_eq_one (2 : ZMod p)
      rw [eq,pow_one,←one_add_one_eq_two] at bad
      exact (one_ne_zero (α:=ZMod p) (add_eq_left.mp bad)).elim
    rw [eq];exact dvd_pow_self _ zero
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' hp.one_lt.le]
  exact top.trans (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ne))

theorem divisor_returns (hb : Stem r b) (dv : m∣2^b-1) : m ≡ 1 [MOD r] := by
  induction m using Nat.recOnMul with
  | zero =>
    have := Nat.one_lt_pow hb.positive.ne' (by decide : 1< (2:ℕ))
    rw [zero_dvd_iff] at dv;omega
  | one => rfl
  | prime p hp => exact prime_returns hp hb dv
  | mul x y hx hy =>
    simpa only [one_mul] using (hx ((dvd_mul_right ..).trans dv)).mul
      (hy ((dvd_mul_left ..).trans dv))

theorem prime_eight (hp : p.Prime) (odd : b%2=1) (dv : p∣2^b-1) :
    p%8=1 ∨ p%8=7 := by
  let : Fact p.Prime := ⟨hp⟩
  have pow := pow_returns dv
  have ne : p≠2 := by
    rintro rfl
    have eq : (2 : ZMod 2)=0 := by simpa using (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl _)
    rw [eq,zero_pow (by omega : b≠0)] at pow
    exact zero_ne_one pow
  apply (ZMod.exists_sq_eq_two_iff ne).mp
  refine ⟨(2 : ZMod p)^((b+1)/2),?_⟩
  rw [←pow_add,show (b+1)/2+(b+1)/2=b+1 by omega,pow_succ,pow,one_mul]

theorem divisor_eight (odd : b%2=1) (dv : m∣2^b-1) :
    m%8=1 ∨ m%8=7 := by
  induction m using Nat.recOnMul with
  | zero =>
    have := Nat.one_lt_pow (by omega : b≠0) (by decide : 1< (2:ℕ))
    rw [zero_dvd_iff] at dv;omega
  | one => decide
  | prime p hp => exact prime_eight hp odd dv
  | mul x y hx hy =>
    rw [Nat.mul_mod]
    rcases hx ((dvd_mul_right ..).trans dv) with e|e <;>
      rcases hy ((dvd_mul_left ..).trans dv) with f|f <;> rw [e,f] <;> decide

theorem frobenius (hp : p.Prime) : 2^p ≡ 2 [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,ZMod.pow_card]

theorem Stem.starts (hb : Stem p b) : 2^b ≡ 2 [MOD p] := by
  obtain ⟨hp,a,rfl⟩ := hb
  induction a with
  | zero => rw [pow_zero,pow_one]
  | succ a ih =>
    rw [pow_succ,pow_mul]
    exact (ih.pow p).trans (frobenius hp)

theorem row_digit (hp : p.Prime) (same : n ≡ y [MOD p]) (small : k<p) :
    ways n k ≡ ways y k [MOD p] := by
  rw [paired,paired]
  have clos : n+1 ≡ y+1 [MOD p^1] := by rw [pow_one];exact same.add_right 1
  exact (read_count hp clos (by rwa [pow_one])).add_left _

end Window.Inside
