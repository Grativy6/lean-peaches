import LockedCenter

namespace Window.Growing
open Window.K Window.Meters Window.Turn

-- With odd k the forced small row is (k-3)/2.
def baseBits (k : ℕ) := if k%2=0 then 0 else k/2
def jump (k : ℕ) := if k%2=0 then 1 else 1+k.log2+k/2

variable {k m n d L H b c g r : ℕ}

theorem odd_floor (hk : k=2*r+3)
    (long : 1+k.log2+(r+1)≤g)
    (dv : (2:ℤ)^g ∣ shift k m) :
    ¬2^(r+1) ∣ ways m k := by
  have d : (2:ℤ)^(1+(k.log2+(r+1))) ∣ shift k m :=
    dvd_trans (pow_dvd_pow _ (by omega : 1+(k.log2+(r+1))≤g)) dv
  rw [pow_add,pow_one,show shift k m=2*((m:ℤ)-r) by unfold shift;omega] at d
  have e : r ≡ m [MOD 2^(k.log2+(r+1))] := by
    rw [Nat.modEq_iff_dvd]
    exact_mod_cast (mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).mp d
  have h := power_repeat (k:=k) (d:=r+1) e
  rw [saturated _ _ (by omega : r≤k)] at h
  intro t
  have u := Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr t))
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp u
  omega

theorem no_alignment (hk : 2≤k) (long : jump k≤g)
    (paid : 2^baseBits k∣ways m k)
    (same : shift k m=2^g*shift k n) : False := by
  have dv : (2:ℤ)^g ∣ shift k m := ⟨shift k n,same⟩
  by_cases par : k%2=0
  · have one : 1≤g := by simpa [jump,par] using long
    have two := dvd_trans (pow_dvd_pow (2:ℤ) one) dv
    rw [pow_one,shift] at two
    omega
  · let s := k/2-1
    have eq : k=2*s+3 := by unfold s;omega
    have len : 1+k.log2+(s+1)≤g := by unfold jump at long;rw [ite_eq_right par] at long;omega
    rw [baseBits,ite_eq_right par,show k/2=s+1 by omega] at paid
    exact odd_floor eq len dv paid

theorem forbidden_pair (hk : 2≤k) (a : Front k L n b) (z : Front k H m c)
    (late : beginAt k g≤b/k)
    (left : askHigh k g b≤L) (right : askHigh k g c≤H)
    (long : jump k≤g) (pair : c=b+k*g) (paid : 2^baseBits k∣ways m k) : False :=
  no_alignment hk long paid (locked hk a z late left right pair)

theorem forced_miss (hk : 2≤k) (late : beginAt k g≤b/k)
    (left : askHigh k g b≤L) (right : askHigh k g c≤H)
    (long : jump k≤g) (pair : c=b+k*g) (big : baseBits k≤c) (M : ℕ) :
    ¬(∃ x, Echo k (2^baseBits k*M) L x b) ∨
    ¬(∃ y, Echo k (2^baseBits k*M) H y c) := by
  by_cases h : ∃ x, Echo k (2^baseBits k*M) L x b
  · right
    obtain ⟨x,tx⟩ := h
    rintro ⟨y,ty⟩
    have align := ty.2.2.2.2.2.1.of_dvd (dvd_mul_right _ M)
    have div := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 big)
    exact forbidden_pair hk (echo_front tx) (echo_front ty) late left right long
      pair (Nat.modEq_zero_iff_dvd.mp (align.trans div))
  · exact Or.inl h

end Window.Growing
