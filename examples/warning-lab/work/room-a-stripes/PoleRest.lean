import PoleShift

noncomputable section
namespace Stripes.Slide
open Center Finset Polynomial Moments

variable {a b i n k J m d g H j : ℕ}

def rest (a k J i : ℕ) := ∑ j ∈ (range (J+1)).erase i, (w k j:ℚ)/((a:ℚ)-j)

theorem without (le : i ≤ J) (new : b < i) :
    rest i b J i = shortMoment b i b := by
  symm
  apply sum_subset
  · intro j mem
    rw [mem_erase,mem_range_succ_iff]
    have := mem_range_succ_iff.mp mem
    omega
  intro j _ absent
  rw [mem_range_succ_iff] at absent
  simp [w,Nat.choose_eq_zero_of_lt (by omega : b < j)]

theorem unscaled (le : i ≤ J) (above : J < a) (k : ℕ) :
    shortMoment k a J*((a:ℚ)-i)=w k i+((a:ℚ)-i)*rest a k J i := by
  have ne : (a:ℚ)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (le.trans_lt above).ne')
  rw [shortMoment,← sum_erase_add _ _ (mem_range_succ_iff.mpr le),add_mul,
    div_mul_cancel₀ _ ne,add_comm,mul_comm,rest]

theorem off_price (le : i ≤ J) (small : J < 2^g)
    (deep : g ≤ d) (near : (2:ℤ)^d ∣ (a:ℤ)-i) (out : j ∈ (range (J+1)).erase i) :
    ∃ t < g, Exact ((i:ℚ)-j) t ∧ Exact ((a:ℚ)-j) t := by
  obtain ⟨ne,mem⟩ := mem_erase.mp out
  have lj := mem_range_succ_iff.mp mem
  obtain ⟨t,ord⟩ := OrderTwo.exists_of_ne (show (i:ℤ)-j≠0 by omega)
  have low : t < g := by
    by_contra! high
    have z := small_zero (dvd_trans (pow_dvd_pow _ high) ord.lower)
      (show ((i:ℤ)-j).natAbs < 2^g by omega)
    omega
  have second : OrderTwo t ((a:ℤ)-j) := by
    rw [show (a:ℤ)-j=(i:ℤ)-j+((a:ℤ)-i) by ring]
    exact ord.add (dvd_trans (pow_dvd_pow _ (by omega)) near)
  exact ⟨t,low,by simpa using Run.of_order ord,by simpa using Run.of_order second⟩

theorem rest_price (le : i ≤ J) (small : J < 2^g)
    (deep : g ≤ d) (near : (2:ℤ)^d ∣ (a:ℤ)-i) (k : ℕ) :
    High (rest a k J i) (-(g:ℤ)) := by
  apply High.sum
  intro j mem
  obtain ⟨t,lo,_,q⟩ := off_price le small deep near mem
  exact ((int_high (w k j)).div q).of_le (by omega)

theorem rest_shift (le : i ≤ J) (small : J < 2^g)
    (deep : g ≤ d) (near : (2:ℤ)^d ∣ (a:ℤ)-i)
    (large : b ≤ k) (dv : 2^d ∣ k-b) :
    High (rest a k J i - rest i b J i) ((d:ℤ)-2*g) := by
  rw [rest,rest,← sum_sub_distrib]
  apply High.sum
  intro j mem
  obtain ⟨t,lo,p,q⟩ := off_price le small deep near mem
  have same := high_int.mpr near
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at same
  have first := (weight_diff large dv j).div q
  have last := (mul_int same (w b j)).div (p.mul q)
  have := Nat.log_le_self 2 j
  convert (first.of_le (by omega : (d:ℤ)-2*g ≤ ↑(d+j-Nat.log 2 j:ℕ)-t)).sub
    (last.of_le (by omega)) using 1
  have pn := p.ne
  have qn := q.ne
  field_simp
  ring

theorem old_sample (le : i ≤ J) (above : J < a) (small : J < 2^g)
    (low : b ≤ J) (large : b ≤ k) (dv : 2^d ∣ k-b)
    (deep : b+2*g < d) (near : (2:ℤ)^d ∣ (a:ℤ)-i)
    (hit : High (shortMoment k a J) H) : b < i := by
  have same := high_int.mpr near
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at same
  have pay := hit.mul same
  rw [unscaled le above] at pay
  have left := same.mul (rest_price le small (by omega) near k)
  have current := (pay.of_le (by omega : (d:ℤ)-g ≤ H+d)).sub (left.of_le (by omega))
  rw [add_sub_cancel_right] at current
  have back := current.sub ((weight_diff large dv i).of_le (by have := Nat.log_le_self 2 i;omega))
  rw [sub_sub_cancel] at back
  by_contra! prior
  have val := (weight prior).le back
  have top := (Nat.factorization_choose_le_log (n:=b) (p:=2) (k:=i)).trans
    ((Nat.log_mono_right (low.trans small.le)).trans (Nat.log_pow (by decide) g).le)
  omega

end Stripes.Slide
