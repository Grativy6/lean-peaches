import PreservedDigits

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

/-- The first 27 terms, with all denominators multiplied through.
    The short recurrence supplies the binomial coefficients. -/
def accum (a b i : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | j+1 =>
    let (num,den) := accum a b i j
    let t := ((a:ℤ)-j)^i
    let weight := (-2:ℤ)^j*(stage b 0 0 j).2.2
    (num*t+weight*den,den*t)

theorem accum_eq (le : n ≤ a) (b i : ℕ) :
    ∑ j ∈ range n, (w b j:ℚ)/((a:ℚ)-j)^i=
      ((accum a b i n).1:ℚ)/((accum a b i n).2:ℚ) ∧
      ((accum a b i n).2:ℚ)≠0 := by
  induction n with
  | zero => simp [accum]
  | succ j ih =>
    obtain ⟨prev,live⟩ := ih (by omega)
    have ne : (a:ℚ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : a ≠ j))
    rw [sum_range_succ,prev,accum]
    simp only [stage_eq,w,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
      Int.cast_sub,Int.cast_neg,Int.cast_ofNat]
    exact ⟨by field_simp,mul_ne_zero live (pow_ne_zero _ ne)⟩

def bill (a b t : ℕ) : Prop :=
  (2:ℤ)^47 ∣ (accum a b 1 27).1 ∧
  ¬(2:ℤ)^31 ∣ (accum a b 1 27).2 ∧
  OrderTwo t (accum a b 2 27).1 ∧ OrderTwo 60 (accum a b 2 27).2

theorem small_prices (big : 27 ≤ a) (check : bill a b t) :
    High (sampleSum a b 1) 17 ∧ Exact (sampleSum a b 2) ((t:ℤ)-60) := by
  obtain ⟨left,right,num,den⟩ := check
  rw [sampleSum,sampleSum,(accum_eq big b 1).1,(accum_eq big b 2).1]
  obtain ⟨u,ord⟩ := OrderTwo.exists_of_ne (show (accum a b 1 27).2≠0 by
    exact_mod_cast (accum_eq big b 1).2)
  have low : u ≤ 30 := by
    by_contra! bad
    exact right (dvd_trans (pow_dvd_pow _ bad) ord.lower)
  exact ⟨((high_int.mpr left).div (of_order ord)).of_le (by omega),
    (of_order num).div (of_order den)⟩

theorem Prefix.stable (p : Prefix A a n) (low : b < 2^19) (rem : k%2^19=b) :
    High (sampleSum A k 2-sampleSum A b 2) 3 := by
  have le : b ≤ k := rem ▸ Nat.mod_le _ _
  have dv : 2^19 ∣ k-b := (Nat.modEq_iff_dvd' le).mp
    (show b ≡ k [MOD 2^19] from (Nat.mod_eq_of_lt low).trans rem.symm)
  rw [sampleSum,sampleSum,← sum_sub_distrib]
  apply High.sum
  intro j mem
  obtain ⟨u,cheap,_,price⟩ := p.short_order (mem_range.mp mem)
  rw [← sub_div]
  by_cases zero : j=0
  · simp [w,zero,High]
  by_cases two : j=2
  · subst j
    have := price.unique (show Exact ((A:ℚ)-(2:ℕ)) (3:ℕ) by simpa using p.dominant.second)
    exact ((weight_diff le dv 2).div price.sq).of_le (by rw [show Nat.log 2 2=1 by decide];omega)
  have margin := p.dominant.margin j u (by omega) two
    (by have := p.limits;have := mem_range.mp mem;omega) price
  exact ((weight_diff le dv j).div price.sq).of_le (by omega)

theorem Prefix.readings (p : Prefix A a n) (small : b < 2^19) (fee : bill a b t)
    (limit : t ≤ 62) :
    High (moment A b 1) 17 ∧ ∀ k, k%2^19=b → Exact (moment A k 2) ((t:ℤ)-60) := by
  obtain ⟨lin,sec⟩ := small_prices (by have := p.limits;omega) fee
  have left := ((p.tail b).1.add (p.shift_sum b).1).add lin
  rw [sub_add_sub_cancel,sub_add_cancel] at left
  refine ⟨left,fun k rem => ?_⟩
  have reach := ((p.tail k).2.add (p.stable small rem)).add (p.shift_sum b).2
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at reach
  have answer := sec.add (reach.of_le (by omega))
  rwa [add_comm,sub_add_cancel] at answer

set_option maxRecDepth 10000 in
theorem costs :
    bill 138 518222 62 ∧ bill 138 6203 58 ∧
    bill 394 122318 59 ∧ bill 394 402363 58 ∧
    bill 650 234062 59 ∧ bill 650 290875 58 := by
  unfold bill
  repeat' first | apply And.intro | apply OrderTwo.mk
  all_goals decide +kernel

end Stripes.Lifted
