import clients.TurnSlack

/-! # Elementary lower and upper bounds for the moving row's billing window

The lower bound discards multiples of squares. For the upper bound we retain the
actual fractional parts of H/d and discard multiples of 4 and 9. -/

namespace CleanPeaches.PrimeTurn
open Finset MovingPair
open scoped ArithmeticFunction.Moebius

private theorem sum_addresses {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ d ∈ Icc 1 n, f d = ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (Nat.succ_pos n),sum_range_succ,ih]

/-- A uniform finite bound for discarding multiples of squares in an interval. -/
theorem reciprocal_squares (n : ℕ) :
    (∑ i ∈ range n, 1/((i : ℚ)+2)^2) ≤ 3/4 := by
  cases n with
  | zero => norm_num
  | succ n =>
    let v (i : ℕ) : ℚ := 1/((i : ℚ)+2)
    have step (i : ℕ) : 1/(((i+1 : ℕ) : ℚ)+2)^2 ≤ v i-v (i+1) := by
      dsimp only [v]
      push_cast
      have h : (i : ℚ)+1+2 = (i+2)+1 := by ring
      rw [h]
      have diff : 1/((i : ℚ)+2)-1/(i+2+1) = 1/((i+2)*(i+2+1)) := by field_simp; ring
      rw [diff]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith : (i : ℚ)+2 ≤ i+2+1) (by positivity)
    have total := sum_le_sum (s := range n) (fun i _ ↦ step i)
    rw [sum_range_sub'] at total
    rw [sum_range_succ']
    norm_num [v] at total ⊢
    have hn : 0 ≤ ((n : ℚ)+2)⁻¹ := by positivity
    linarith only [total,hn]

/-- At least H/4 positive integers through H are squarefree. No prime number
theorem or squarefree asymptotic is needed for this coarse lower bound. -/
theorem four_count (H : ℕ) : H ≤ 4 * freeCount H := by
  let bad := (Icc 1 H).filter (fun d ↦ ¬Squarefree d)
  let mult (i : ℕ) := (Ioc 0 H).filter (fun d ↦ (i+2)^2 ∣ d)
  have cover : bad ⊆ (range H).biUnion mult := by
    intro d hd
    obtain ⟨bounds,ns⟩ := mem_filter.mp hd
    obtain ⟨pos,le⟩ := mem_Icc.mp bounds
    rw [Nat.squarefree_iff_prime_squarefree] at ns
    push Not at ns
    obtain ⟨p,hp,div⟩ := ns
    have pd : p ∣ d := dvd_trans (dvd_mul_right p p) div
    have psmall := Nat.le_of_dvd pos pd
    have two := hp.two_le
    refine mem_biUnion.mpr ⟨p-2,mem_range.mpr (by omega),mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos,le⟩,?_⟩⟩
    simpa only [Nat.sub_add_cancel two,pow_two] using div
  have bound : bad.card ≤ ∑ i ∈ range H, H/(i+2)^2 := by
    simpa only [mult,Nat.Ioc_filter_dvd_card_eq_div] using (card_le_card cover).trans card_biUnion_le
  have rat (i : ℕ) : ((H/(i+2)^2 : ℕ) : ℚ) ≤ (H : ℚ)*(1/(i+2)^2) := by
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast Nat.div_mul_le_self H ((i+2)^2)
  have chain : (bad.card : ℚ) ≤ (H : ℚ)*(3/4) := calc
    _ ≤ ∑ i ∈ range H, ((H/(i+2)^2 : ℕ) : ℚ) := by exact_mod_cast bound
    _ ≤ ∑ i ∈ range H, (H : ℚ)*(1/(i+2)^2) := sum_le_sum (fun i _ ↦ rat i)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (reciprocal_squares H) (by positivity)
  have count : freeCount H + bad.card = H := by
    simp only [freeCount,bad,card_filter_add_card_filter_not,Nat.card_Icc,add_tsub_cancel_right]
  have countQ : (freeCount H : ℚ) + bad.card = H := by exact_mod_cast count
  exact_mod_cast (show (H : ℚ) ≤ 4*(freeCount H : ℚ) by linarith only [chain,countQ])

/-- The floor identity writes the last coefficient as one plus a signed sum
of fractional remainders. Keeping their absolute values gives an elementary cap. -/
def weight (H d : ℕ) : ℚ :=
  (if Squarefree d then (1 : ℚ) else 0)*(1+((H%d : ℕ) : ℚ)/d)

theorem amplitude_le_weights {H : ℕ} (hH : 0 < H) :
    (base H).amplitude ≤ (∑ d ∈ Icc 1 H, weight H d) + 3 := by
  let t (d : ℕ) : ℚ := ((H%d : ℕ) : ℚ)/d
  let s (d : ℕ) : ℚ := if Squarefree d then 1 else 0
  let F : ℚ := ∑ d ∈ Icc 1 H, s d*t d
  have abs_mu (d : ℕ) : |(μ d : ℚ)| = s d := by
    rw [←Int.cast_abs,ArithmeticFunction.abs_moebius]
    dsimp [s]; split <;> simp
  have floors : (∑ d ∈ Icc 1 H, (μ d : ℚ)*((H/d : ℕ) : ℚ)) = 1 := by
    have eq := MovingPair.floor_reading H H
    rw [Nat.div_eq_of_lt (Nat.lt_succ_self H)] at eq
    simp only [Nat.cast_zero,mul_zero,sub_zero,base_value] at eq
    exact eq.symm.trans (FirstPower.fits H H hH le_rfl)
  have identity : (H : ℚ)*FirstPower.moebiusSlope H = 1+∑ d ∈ Icc 1 H, (μ d : ℚ)*t d := by
    rw [FirstPower.moebiusSlope,mul_sum,←floors,←sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    have pos := (mem_Icc.mp hd).1
    have h : ((H%d : ℕ) : ℚ) + (d : ℚ)*((H/d : ℕ) : ℚ) = H := by exact_mod_cast Nat.mod_add_div H d
    dsimp [t]
    field_simp
    linear_combination -(μ d : ℚ) * h
  have norm : (H : ℚ)*|FirstPower.moebiusSlope H| ≤ 1+F := by
    rw [← abs_of_nonneg (Nat.cast_nonneg H : 0 ≤ (H : ℚ))] at ⊢
    rw [←abs_mul,identity]
    have bound := abs_sum_le_sum_abs (fun d : ℕ ↦ (μ d : ℚ)*t d) (Icc 1 H)
    have single (d : ℕ) : |(μ d : ℚ)*t d| = s d*t d := by
      rw [abs_mul,abs_mu,abs_of_nonneg (by dsimp [t]; positivity)]
    simpa only [abs_one,single,F] using (abs_add_le 1 _).trans (add_le_add (le_refl |(1 : ℚ)|) bound)
  have Fcap : F ≤ H := calc
    _ ≤ ∑ _d ∈ Icc 1 H, (1 : ℚ) := by
      apply sum_le_sum
      intro d hd
      have pos := (mem_Icc.mp hd).1
      have le : t d ≤ 1 := by
        dsimp [t]
        rw [div_le_one (by exact_mod_cast pos)]
        exact_mod_cast (Nat.mod_lt H pos).le
      by_cases sq : Squarefree d <;> simp [s,sq,le]
    _ = _ := by simp
  have H1 : (1 : ℚ) ≤ H := by exact_mod_cast hH
  have crude : |FirstPower.moebiusSlope H| ≤ 2 := by
    by_contra! h
    nlinarith only [norm,Fcap,H1,mul_pos (Nat.cast_pos.mpr hH : 0 < (H : ℚ)) (sub_pos.mpr h)]
  have weightSum : (∑ d ∈ Icc 1 H, weight H d) = (freeCount H : ℚ)+F := by
    simp only [weight,mul_add,mul_one,sum_add_distrib,F,t,s]
    simp [freeCount]
  rw [base_amplitude hH,weightSum,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((H+1 : ℕ) : ℚ)),Nat.cast_add_one]
  linarith only [norm,crude]

-- A window of 36 consecutive addresses contains exactly 24 integers not divisible
-- by 4 or 9. Every squarefree positive integer is among them.
private def eligible (d : ℕ) : ℚ := if d%4 ≠ 0 ∧ d%9 ≠ 0 then 1 else 0

private def cap (i : ℕ) : ℚ :=
  if i=0 then 2 else min 2 (1+331/(i : ℚ)-((330/(i+1) : ℕ) : ℚ))

private theorem blocks (f : ℕ → ℚ) (n w : ℕ) :
    ∑ k ∈ range (n*w), f k = ∑ j ∈ range n, ∑ r ∈ range w, f (j*w+r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

private theorem eligible_shift (j k : ℕ) : eligible (j*36+k) = eligible k := by
  have h4 : (j*36+k)%4=k%4 := by rw [show j*36+k=j*9*4+k by ring,Nat.mul_add_mod_self_right]
  have h9 : (j*36+k)%9=k%9 := by rw [show j*36+k=j*4*9+k by ring,Nat.mul_add_mod_self_right]
  simp only [eligible,h4,h9]

private theorem bin_count (m i : ℕ) :
    ∑ r ∈ range (m*36), eligible (i*(m*36)+r+1) = (m : ℚ)*24 := by
  rw [blocks]
  have cell (j r : ℕ) : eligible (i*(m*36)+(j*36+r)+1) = eligible (r+1) := by
    rw [show i*(m*36)+(j*36+r)+1 = (i*m+j)*36+(r+1) by ring,eligible_shift]
  simp_rw [cell]
  have count : ∑ r ∈ range 36, eligible (r+1) = 24 := by decide +kernel
  simp [count]

set_option maxRecDepth 10000 in
private theorem bin_budget : (∑ i ∈ range 331, cap i) * 24 ≤ (330:ℚ)*36 := by decide +kernel

private theorem bin_weight {H n i r : ℕ} (hn : 0 < n) (lo : 330*n ≤ H) (hi : H ≤ 331*n)
    (hr : r < n) :
    weight H (i*n+r+1) ≤ eligible (i*n+r+1) * cap i := by
  let d := i*n+r+1
  let J := 330/(i+1)
  have hd : 0 < d := Nat.succ_pos _
  have hD : 0 < (d : ℚ) := Nat.cast_pos.mpr hd
  have upper : d ≤ (i+1)*n := by dsimp [d]; rw [Nat.succ_mul]; omega
  have floorBound : J ≤ H/d := (Nat.le_div_iff_mul_le hd).2 <| calc
    J*d ≤ J*((i+1)*n) := Nat.mul_le_mul_left J upper
    _ = (J*(i+1))*n := (Nat.mul_assoc ..).symm
    _ ≤ 330*n := Nat.mul_le_mul_right n (Nat.div_mul_le_self 330 (i+1))
    _ ≤ H := lo
  have frac : ((H%d : ℕ):ℚ)/d ≤ 1 := (div_le_one hD).2 (by exact_mod_cast (Nat.mod_lt H hd).le)
  have cell : 1+((H%d : ℕ):ℚ)/d ≤ cap i := by
    by_cases zero : i=0
    · rw [cap,ite_eq_left zero]; linarith
    · rw [cap,ite_eq_right zero]
      refine le_min (by linarith) ?_
      have ip : 0 < (i : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)
      have hi' : H*i ≤ 331*d := calc
        _ ≤ (331*n)*i := Nat.mul_le_mul_right i hi
        _ = 331*(i*n) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 331 (by dsimp [d]; omega)
      have ratios : (H : ℚ)/d ≤ 331/(i : ℚ) := (div_le_div_iff₀ hD ip).2 (by exact_mod_cast hi')
      have eq : (H : ℚ)/d = ((H/d : ℕ):ℚ) + ((H%d : ℕ):ℚ)/d := by
        apply (div_eq_iff hD.ne').2
        field_simp
        have h : ((H%d : ℕ):ℚ)+(d : ℚ)*((H/d : ℕ):ℚ)=H := by exact_mod_cast Nat.mod_add_div H d
        linarith only [h]
      have f : (J : ℚ) ≤ ((H/d : ℕ):ℚ) := by exact_mod_cast floorBound
      change _ ≤ 1+331/(i : ℚ)-(J : ℚ)
      linarith only [ratios,eq,f]
  change weight H d ≤ eligible d * cap i
  by_cases sf : Squarefree d
  · have four : ¬4 ∣ d := (Nat.squarefree_iff_prime_squarefree.mp sf) 2 Nat.prime_two
    have nine : ¬9 ∣ d := (Nat.squarefree_iff_prime_squarefree.mp sf) 3 (by decide)
    simpa only [weight,eligible,ite_eq_left sf,
      ite_eq_left (show d%4 ≠ 0 ∧ d%9 ≠ 0 from
        ⟨fun h ↦ four (Nat.dvd_iff_mod_eq_zero.mpr h), fun h ↦ nine (Nat.dvd_iff_mod_eq_zero.mpr h)⟩),
      one_mul] using cell
  · have capNonneg : 0 ≤ cap i := (by positivity : (0:ℚ) ≤ 1+((H%d : ℕ):ℚ)/d).trans cell
    simp only [weight,ite_eq_right sf,zero_mul,eligible]
    split <;> simp [capNonneg]

/-- A deliberately coarse explicit threshold. It arises only from fitting 331 complete
bins of a 36-address sieve. The finite inequality for their caps is checked in Lean. -/
theorem weight_budget {H : ℕ} (large : 3944196 ≤ H) :
    (∑ d ∈ Icc 1 H, weight H d) ≤ (H : ℚ) := by
  let m := H/11916+1
  let n := m*36
  have hn : 0 < n := by dsimp [n,m]; omega
  have lo : 330*n ≤ H := by dsimp [n,m]; omega
  have hi : H ≤ 331*n := by dsimp [n,m]; omega
  have bin (i : ℕ) : ∑ r ∈ range n, weight H (i*n+r+1) ≤ ((m : ℚ)*24)*cap i := calc
    _ ≤ ∑ r ∈ range n, eligible (i*n+r+1)*cap i :=
      sum_le_sum (fun r hr ↦ bin_weight hn lo hi (mem_range.mp hr))
    _ = _ := by rw [←sum_mul,bin_count]
  calc
    _ = ∑ k ∈ range H, weight H (k+1) := sum_addresses ..
    _ ≤ ∑ k ∈ range (331*n), weight H (k+1) := sum_le_sum_of_subset_of_nonneg (range_mono hi)
      (fun k _ _ ↦ by unfold weight; split <;> positivity)
    _ = ∑ i ∈ range 331, ∑ r ∈ range n, weight H (i*n+r+1) := blocks (fun k ↦ weight H (k+1)) 331 n
    _ ≤ ∑ i ∈ range 331, ((m : ℚ)*24)*cap i := sum_le_sum (fun i _ ↦ bin i)
    _ = (m : ℚ)*((∑ i ∈ range 331, cap i)*24) := by rw [← mul_sum]; ring
    _ ≤ (m : ℚ)*(330*36) := mul_le_mul_of_nonneg_left bin_budget (by positivity)
    _ ≤ _ := by exact_mod_cast (show m*(330*36) ≤ H by dsimp [n] at lo; omega)

theorem window_late {H : ℕ} (large : 40 ≤ H) : 2*(H+4) ≤ (base H).window H := by
  have hH : 0 < H := by omega
  let A := (base H).amplitude
  have lowA : (H : ℚ)/4 ≤ A := by
    have h : (H : ℚ) ≤ 4*freeCount H := by exact_mod_cast four_count H
    change (H : ℚ)/4 ≤ (base H).amplitude
    rw [base_amplitude hH]
    linarith only [h,abs_nonneg (((H+1 : ℕ) : ℚ)*FirstPower.moebiusSlope H)]
  have weak : A^2 ≤ ((base H).window H : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h40 : (40 : ℚ) ≤ H := by exact_mod_cast large
  have sq := pow_le_pow_left₀ (by positivity) lowA 2
  have needed : 2*((H:ℚ)+4) ≤ ((base H).window H : ℚ) := by
    nlinarith only [weak,sq,h40,mul_nonneg (sub_nonneg.mpr h40) (Nat.cast_nonneg H : (0:ℚ) ≤ H)]
  exact_mod_cast needed

theorem window_short {H : ℕ} (hH : 0 < H) (bound : (∑ d ∈ Icc 1 H, weight H d) ≤ (H : ℚ)) :
    (base H).window H < (H+3)*(H+4) := by
  have pos : 0 ≤ (base H).amplitude := by unfold ResidueRow.amplitude; positivity
  have highA := (amplitude_le_weights hH).trans (add_le_add_left bound 3)
  have am : (base H).amplitude^2 ≤ (((H+3)^2 : ℕ) : ℚ) := by
    push_cast; exact pow_le_pow_left₀ pos highA 2
  have hwindow : (base H).window H ≤ (H+3)^2 :=
    max_le (by nlinarith only [Nat.zero_le H]) (Nat.ceil_le.mpr am)
  exact hwindow.trans_lt (by nlinarith only [Nat.zero_le H])

/-- Both inputs to the prime test hold on the actual baseline window throughout
the stated range. -/
theorem actual_band {H : ℕ} (large : 3944196 ≤ H) :
    2*(H+4) ≤ (base H).window H ∧ (base H).window H < (H+3)*(H+4) :=
  ⟨window_late (by omega),window_short (by omega) (weight_budget large)⟩

/-- For every sufficiently large cutoff the *same two labels* admit a nonzero
rational turn that strictly reduces the actual finite bill in its own window. -/
theorem strict_descent {H : ℕ} (large : 3944196 ≤ H) :
    ∃ a : ℚ, 0 < |a| ∧ (row H a).FitsThrough H ∧ (row H a).window H = (base H).window H ∧
      (row H a).bill H < (base H).bill H :=
  strict_descent_of_window (by omega) (actual_band large).1 (actual_band large).2

end CleanPeaches.PrimeTurn
