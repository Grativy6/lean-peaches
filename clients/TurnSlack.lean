import clients.PrimeTurn

/-! # Room to turn the two new labels in the original billing window

A prime in the top half of the Möbius slope survives the final multiplier H+1.
The integer part of the amplitude cannot remove it. Therefore the square of the
amplitude lies strictly below the integer ceiling that defines the window. -/

namespace CleanPeaches.PrimeTurn
open Finset MovingPair ResidueRow
open scoped ArithmeticFunction.Moebius

def freeCount (H : ℕ) : ℕ := ((Icc 1 H).filter Squarefree).card

theorem base_amplitude {H : ℕ} (hH : 0 < H) :
    (base H).amplitude = (freeCount H : ℚ) + |((H+1 : ℕ) : ℚ)*FirstPower.moebiusSlope H| := by
  let g (d : ℕ) : ℚ := if Squarefree d then 1 else 0
  let drop (d : ℕ) : ℚ := if d = 1 then 0 else g d
  let tail : ℚ := |((H+1 : ℕ) : ℚ) * FirstPower.moebiusSlope H|
  let f (d : ℕ) : ℚ := if d = H+1 then tail else drop d
  have weights : (base H).amplitude = 1+∑ d ∈ Icc 1 (H+1), f d := by
    change 1+(∑ d : ↥(Icc 1 (H+1)), _) = _
    rw [← sum_coe_sort (Icc 1 (H+1)) f]
    congr 1
    apply sum_congr rfl
    intro d _
    change |if d.val = 1 then 0 else if d.val = H+1 then _ else -(μ d.val : ℚ)| = f d.val
    by_cases endpt : d.val = H+1
    · simp [f,tail,endpt,hH.ne']
    · by_cases isone : d.val = 1
      · simp [f,drop,isone,hH.ne']
      · simp only [ite_eq_right isone, ite_eq_right endpt, abs_neg, f, drop, g]
        rw [← Int.cast_abs, ArithmeticFunction.abs_moebius]
        split <;> simp
  have cut : (∑ d ∈ Icc 1 (H+1), f d) = (∑ d ∈ Icc 1 H, drop d) + tail := by
    rw [sum_Icc_succ_top (Nat.succ_pos H)]
    congr 1
    · apply sum_congr rfl
      intro d hd
      have ne : d ≠ H+1 := by have := (mem_Icc.mp hd).2; omega
      simp [f,ne]
    · simp [f]
  have count : (∑ d ∈ Icc 1 H, g d) = (freeCount H : ℚ) := by
    simp [g,freeCount]
  have restore (d : ℕ) : g d = (if d=1 then 1 else 0) + drop d := by
    by_cases h : d=1 <;> simp [h,drop,g]
  have first : (∑ d ∈ Icc 1 H, g d) = 1 + ∑ d ∈ Icc 1 H, drop d := by
    simp_rw [restore, sum_add_distrib]
    simp [hH.ne']
  rw [weights,cut,← count,first]
  ring

/-- A prime occurring once among the reciprocal denominators survives in the slope. -/
theorem norm_slope {p H : ℕ} [Fact p.Prime] (hpH : p ≤ H) (onlyOne : H+1 < 2*p) :
    padicNorm p (FirstPower.moebiusSlope H) = p := by
  have hp := (Fact.out : p.Prime)
  apply IsolatedPrime.isolated (Icc 1 H) (fun d ↦ (μ d : ℚ)/d) (mem_Icc.mpr ⟨hp.pos,hpH⟩)
  · rw [ArithmeticFunction.moebius_apply_prime hp,Int.cast_neg,Int.cast_one,padicNorm.div,
      padicNorm.neg,padicNorm.one,padicNorm.padicNorm_p_of_prime]
    simp
  · intro j hj
    obtain ⟨ne,hj'⟩ := mem_erase.mp hj
    obtain ⟨hj₁,hjH⟩ := mem_Icc.mp hj'
    have no := IsolatedPrime.not_dvd_below_twice hj₁ (by omega : j < 2*p) ne
    rw [padicNorm.div,(padicNorm.nat_eq_one_iff j).2 no,div_one]
    exact padicNorm.of_int _

/-- At H ≥ 4 the ceiling defining the baseline window always has positive slack. -/
theorem window_slack {H : ℕ} (large : 4 ≤ H) : (base H).amplitude^2 < ((base H).window H : ℚ) := by
  obtain ⟨p,hp,inside,onlyOne⟩ := IsolatedPrime.upper_prime large
  have : Fact p.Prime := ⟨hp⟩
  have last : padicNorm p (((H+1 : ℕ) : ℚ) * FirstPower.moebiusSlope H) = p := by
    have no := IsolatedPrime.not_dvd_below_twice (by omega : 0 < H+1) onlyOne (by omega : H+1 ≠ p)
    rw [padicNorm.mul,(padicNorm.nat_eq_one_iff _).2 no,norm_slope inside onlyOne,one_mul]
  have absolute (x : ℚ) : padicNorm p |x| = padicNorm p x := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,padicNorm.neg]
  have big : 1 < (p : ℚ) := by exact_mod_cast hp.one_lt
  have small := padicNorm.of_nat (p := p) (freeCount H)
  have measured : padicNorm p (base H).amplitude = p := by
    rw [base_amplitude (by omega : 0 < H),padicNorm.add_eq_max_of_ne (by
      rw [absolute,last]; linarith only [small,big]),absolute,last,max_eq_right (small.trans big.le)]
  have weak : (base H).amplitude^2 ≤ ((base H).window H : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  apply lt_of_le_of_ne weak
  intro eq
  have h := congrArg (padicNorm p) eq
  rw [pow_two,padicNorm.mul,measured] at h
  have bounded := padicNorm.of_nat (p := p) ((base H).window H)
  nlinarith only [h,bounded,big,mul_self_lt_mul_self (by decide : (0 : ℚ) ≤ 1) big]

private theorem amplitude_disjoint (r s : ResidueRow) (a : ℚ) (dis : Disjoint r.support s.support) :
    (r.addScaled s a).amplitude = r.amplitude + |a| * (s.amplitude-1) := by
  let U := r.support ∪ s.support
  have mass (t : ResidueRow) (ht : t.support ⊆ U) :
      ∑ i ∈ U, |t.coeff i| = t.amplitude-1 := by
    rw [← sum_subset ht (fun i _ hi ↦ by simp [coeff,hi])]
    unfold amplitude
    rw [add_sub_cancel_left, ← sum_coe_sort]
    apply sum_congr rfl
    intro d _
    simp [coeff,d.property]
  have separate (d : ℕ) : |r.coeff d + a*s.coeff d| = |r.coeff d| + |a| * |s.coeff d| := by
    by_cases inR : d ∈ r.support
    · have zero : s.coeff d = 0 := by simp [coeff,Finset.disjoint_left.mp dis inR]
      simp [zero]
    · have zero : r.coeff d = 0 := by simp [coeff,inR]
      simp [zero,abs_mul]
  change 1 + (∑ d : ↥U, |r.coeff d.val + a*s.coeff d.val|) = _
  rw [sum_coe_sort U (fun d : ℕ ↦ |r.coeff d + a*s.coeff d|)]
  simp_rw [separate]
  rw [sum_add_distrib,←mul_sum,mass r subset_union_left,mass s subset_union_right]
  ring

/-- The original and added labels are disjoint. Both signs pay exactly the same
amplitude increment, namely the sum of the two labels times the magnitude. -/
theorem turn_amplitude (H : ℕ) (a : ℚ) :
    (row H a).amplitude = (base H).amplitude + |a| * (2*(H : ℚ)+7) := by
  have dis : Disjoint (base H).support (pair H).support := by
    apply Finset.disjoint_left.mpr
    intro d hd hp
    have small := (mem_Icc.mp hd).2
    change d ∈ ({H+3,H+4} : Finset ℕ) at hp
    simp only [mem_insert,mem_singleton] at hp
    omega
  have mass : (pair H).amplitude-1 = 2*(H : ℚ)+7 := by
    let f (d : ℕ) : ℚ := |if d=H+3 then ((H+3 : ℕ) : ℚ) else -((H+4 : ℕ) : ℚ)|
    change 1+(∑ d : ↥({H+3,H+4}:Finset ℕ), f d.val)-1 = _
    have lo : f (H+3) = ((H+3 : ℕ) : ℚ) := by
      dsimp only [f]; rw [ite_eq_left rfl,abs_of_nonneg (by positivity)]
    have hi : f (H+4) = ((H+4 : ℕ) : ℚ) := by
      dsimp only [f]; rw [ite_eq_right (by omega : H+4 ≠ H+3),abs_neg,abs_of_nonneg (by positivity)]
    rw [sum_coe_sort _ f, sum_insert (by simp),sum_singleton,lo,hi]
    push_cast
    ring
  exact (amplitude_disjoint (base H) (pair H) a dis).trans (by rw [mass])

/-- A positive rational radius fits inside the old window whenever its ceiling has slack. -/
theorem positive_radius {H : ℕ} (slack : (base H).amplitude^2 < ((base H).window H : ℚ)) :
    ∃ radius : ℚ, 0 < radius ∧ (row H radius).window H ≤ (base H).window H := by
  let A := (base H).amplitude
  let B := 2*(H : ℚ)+7
  let W : ℚ := (base H).window H
  have Apos : 0 < A := by unfold A amplitude; positivity
  have Bpos : 0 < B := by dsimp [B]; positivity
  let t := min 1 ((W-A^2)/(2*A+1))
  have pos : 0 < t := lt_min (by decide) (div_pos (sub_pos.mpr slack) (by positivity))
  have cap : t ≤ 1 := min_le_left ..
  have pay : t*(2*A+1) ≤ W-A^2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨t/B,div_pos pos Bpos,?_⟩
  unfold window
  apply max_le (le_max_left ..)
  apply Nat.ceil_le.mpr
  have growth : (row H (t/B)).amplitude ≤ A+t := by
    rw [turn_amplitude,abs_of_pos (div_pos pos Bpos)]
    change A + t/B*B ≤ A+t
    rw [div_mul_cancel₀ _ Bpos.ne']
  have nonneg : 0 ≤ (row H (t/B)).amplitude := by unfold amplitude; positivity
  have sq := pow_le_pow_left₀ nonneg growth 2
  have t2 := mul_le_mul_of_nonneg_left cap pos.le
  change (row H (t/B)).amplitude^2 ≤ W
  nlinarith only [sq,t2,pay]

/-- A genuine strict improvement to the row's own finite bill under explicit
window inequalities. The cutoff and both moving labels are unchanged. -/
theorem strict_descent_of_window {H : ℕ} (hH : 4 ≤ H)
    (late : 2*(H+4) ≤ (base H).window H) (short : (base H).window H < (H+3)*(H+4)) :
    ∃ a : ℚ, 0 < |a| ∧ (row H a).FitsThrough H ∧
      (row H a).window H = (base H).window H ∧ (row H a).bill H < (base H).bill H := by
  obtain ⟨r,hr,room⟩ := positive_radius (window_slack hH)
  obtain ⟨a,ha,cap,descent⟩ := exists_smaller_turn H hr room (cross_ne_zero (by omega) late short)
  exact ⟨a,ha,fits H a,le_antisymm ((window_mono H (by simpa [abs_of_pos hr] using cap)).trans room)
    (base_window_le H a),descent⟩

end CleanPeaches.PrimeTurn
