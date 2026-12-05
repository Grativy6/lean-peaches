import clients.TailCancellation

/-! A complementary-divisor reading and a certificate for cancellation on a
whole interval of cutoffs. All labels and interval endpoints are positive integers. -/
namespace CleanPeaches.MertensEnvelope
open Finset MovingPair PaidWindow TailCancellation

def mertens (n : ℕ) : ℚ := ∑ d ∈ Ioc 0 n, (ArithmeticFunction.moebius d : ℚ)

def drift (H : ℕ) : ℚ := ((H+1 : ℕ) : ℚ)*FirstPower.moebiusSlope H - mertens H

/-- Count pairs (j,d) with H < d and j*d ≤ k in the other order. -/
theorem swap (f : ℕ → ℚ) (H k : ℕ) :
    ∑ d ∈ Ioc H k, f d*((k/d : ℕ) : ℚ) =
    ∑ j ∈ Ioc 0 (k/(H+1)), ∑ d ∈ Ioc H (k/j), f d := by
  let js := Ioc 0 (k/(H+1))
  let ds := Ioc H k
  have col (d : ℕ) (hd : d ∈ ds) :
      f d*((k/d : ℕ):ℚ) = ∑ j ∈ js, if j*d ≤ k then f d else 0 := by
    have lower := (mem_Ioc.mp hd).1
    have pos : 0 < d := by omega
    have fit := Nat.div_le_div_left (show H+1 ≤ d by omega) (Nat.succ_pos H) (a:=k)
    have set : js.filter (fun j ↦ j*d ≤ k) = Ioc 0 (k/d) := by
      ext j
      simp only [js,mem_filter,mem_Ioc,←Nat.le_div_iff_mul_le pos]
      omega
    rw [←sum_filter,set,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_comm]
  have row (j : ℕ) (hj : j ∈ js) :
      ∑ d ∈ ds, (if j*d ≤ k then f d else 0) = ∑ d ∈ Ioc H (k/j), f d := by
    have pos := (mem_Ioc.mp hj).1
    have fit := Nat.div_le_self k j
    have set : ds.filter (fun d ↦ j*d ≤ k) = Ioc H (k/j) := by
      ext d
      simp only [ds,mem_filter,mem_Ioc,Nat.mul_comm j d,←Nat.le_div_iff_mul_le pos]
      omega
    rw [←sum_filter,set]
  exact (sum_congr rfl col).trans (sum_comm.trans (sum_congr rfl row))

/-- Each completed lap contributes the same anchor drift and one summatory
Möbius value at the quotient address. -/
theorem lap_reading (H k : ℕ) (hk : 0 < k) :
    err H k = ∑ j ∈ Ioc 0 (k/(H+1)), (mertens (k/j) + drift H) := by
  by_cases small : k ≤ H
  · simp [err,PrefixRigidity.base_fit H k hk small,Nat.div_eq_of_lt (by omega : k<H+1)]
  have bound : H ≤ k := by omega
  let f (d : ℕ) := (ArithmeticFunction.moebius d : ℚ)*((k/d : ℕ):ℚ)
  have atK := floor_reading k k
  rw [PrefixRigidity.base_fit k k hk le_rfl, Nat.div_eq_of_lt (Nat.lt_succ_self k)] at atK
  simp only [Nat.cast_zero,mul_zero,sub_zero] at atK
  rw [show Icc 1 k = Ioc 0 k by ext d; simp; omega] at atK
  have allF : ∑ d ∈ Ioc 0 k, f d = 1 := atK.symm
  have atH := floor_reading H k
  rw [show Icc 1 H = Ioc 0 H by ext d; simp; omega] at atH
  have split := sum_Ioc_consecutive f (Nat.zero_le H) bound
  have beyond : 1 - (base H).value k =
      ∑ d ∈ Ioc H k, f d + ((H+1 : ℕ):ℚ)*FirstPower.moebiusSlope H*((k/(H+1) : ℕ):ℚ) := by
    change (base H).value k = (∑ d ∈ Ioc 0 H, f d) - _ at atH
    linarith only [atH,allF,split]
  rw [err,beyond,show (∑ d ∈ Ioc H k, f d) = _ from swap (fun d ↦ (ArithmeticFunction.moebius d : ℚ)) H k]
  have body (j : ℕ) (hj : j ∈ Ioc 0 (k/(H+1))) :
      ∑ d ∈ Ioc H (k/j), (ArithmeticFunction.moebius d : ℚ) = mertens (k/j) - mertens H := by
    obtain ⟨pos,le⟩ := mem_Ioc.mp hj
    have mult := (Nat.le_div_iff_mul_le (Nat.succ_pos H)).mp le
    have nh := (Nat.le_div_iff_mul_le pos).mpr (by simpa only [Nat.mul_comm] using mult)
    have eq := sum_Ioc_consecutive (fun d ↦ (ArithmeticFunction.moebius d : ℚ))
      (Nat.zero_le H) (show H ≤ k/j by omega)
    dsimp [mertens]
    linarith only [eq]
  rw [sum_congr rfl body]
  unfold drift
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  ring

/-- Any nonnegative increments that cover a one-sided lap reading up to T
give a linear cap at every address k ≤ T. A running maximum emits an increment
only where it sets a new record. The sign may be chosen independently. -/
theorem record_bound (f inc : ℕ → ℚ) {H k T : ℕ} (stop : k ≤ T)
    (pos : ∀ d ∈ Ioc H T, 0 ≤ inc d)
    (covers : ∀ n ∈ Ioc H T, f n ≤ ∑ d ∈ Ioc H n, inc d) :
    ∑ j ∈ Ioc 0 (k/(H+1)), f (k/j) ≤ (k:ℚ)*∑ d ∈ Ioc H T, inc d/d := by
  have below : Ioc H k ⊆ Ioc H T := fun d hd ↦
    mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2.trans stop⟩
  calc
    _ ≤ ∑ j ∈ Ioc 0 (k/(H+1)), ∑ d ∈ Ioc H (k/j), inc d := by
      apply sum_le_sum
      intro j hj
      obtain ⟨jp,upper⟩ := mem_Ioc.mp hj
      have mult := (Nat.le_div_iff_mul_le (Nat.succ_pos H)).mp upper
      have lower := (Nat.le_div_iff_mul_le jp).mpr (by simpa only [Nat.mul_comm] using mult)
      exact covers _ (mem_Ioc.mpr ⟨by omega,(Nat.div_le_self k j).trans stop⟩)
    _ = _ := (swap inc H k).symm
    _ ≤ ∑ d ∈ Ioc H k, (k:ℚ)*(inc d/d) := by
      apply sum_le_sum
      intro d hd
      have dp : (0:ℚ) < d := by exact_mod_cast (show 0<d from (Nat.zero_le H).trans_lt (mem_Ioc.mp hd).1)
      have bound := (le_div_iff₀ dp).2 (show ((k/d : ℕ):ℚ)*d ≤ k by exact_mod_cast Nat.div_mul_le_self k d)
      have scaled := mul_le_mul_of_nonneg_left bound (pos d (below hd))
      exact scaled.trans_eq (by ring)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg below (fun d hd _ ↦ by have := pos d hd; positivity)

/-- Two choices of signs in the record majorant enclose the actual row error. -/
theorem signed_caps {H k T : ℕ} (positive : 0 < k) (stop : k ≤ T)
    (up down : ℕ → ℚ) (hu : ∀ d ∈ Ioc H T, 0 ≤ up d) (hd : ∀ d ∈ Ioc H T, 0 ≤ down d)
    (upper : ∀ n ∈ Ioc H T, mertens n+drift H ≤ ∑ d ∈ Ioc H n, up d)
    (lower : ∀ n ∈ Ioc H T, -(mertens n+drift H) ≤ ∑ d ∈ Ioc H n, down d) :
    -((k:ℚ)*∑ d ∈ Ioc H T, down d/d) ≤ err H k ∧
    err H k ≤ (k:ℚ)*∑ d ∈ Ioc H T, up d/d := by
  rw [lap_reading H k positive]
  have bound := record_bound (fun n ↦ -(mertens n+drift H)) down stop hd lower
  simp only [sum_neg_distrib] at bound
  exact ⟨by linarith only [bound],record_bound _ _ stop hu upper⟩

private theorem width_total (a n : ℕ) :
    ∑ i ∈ range n, weight (a+i) = 1/((a:ℚ)+1)-1/((a:ℚ)+n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold weight
    push_cast
    field_simp
    ring

/-- A whole block of reciprocal-weighted cells can be charged at the better
of a linear and a constant pointwise envelope. The first address is a+1. -/
theorem block_bound (H a n : ℕ) {L C : ℚ}
    (linear : ∀ i < n, magnitude H (a+i+1) ≤ L*((a+i+1 : ℕ):ℚ))
    (flat : ∀ i < n, magnitude H (a+i+1) ≤ C) :
    ∑ i ∈ range n, alignedCell H (a+i) ≤
    min (L^2*n) (C^2*(1/((a:ℚ)+1)-1/((a:ℚ)+n+1))) := by
  apply le_min
  · calc
      _ ≤ ∑ _i ∈ range n, L^2 := by
        apply sum_le_sum
        intro i hi
        let k : ℚ := ((a+i+1:ℕ):ℚ)
        have pos : 0 < k := by dsimp [k]; positivity
        have nn : 0 ≤ magnitude H (a+i+1) := by unfold magnitude; positivity
        have sq := pow_le_pow_left₀ nn (linear i (mem_range.mp hi)) 2
        have form : alignedCell H (a+i) = (magnitude H (a+i+1))^2/(k*(k+1)) := by
          simp only [alignedCell,weight,k,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,one_mul]
          ring
        rw [form]
        apply (div_le_iff₀ (mul_pos pos (by positivity))).2
        change (magnitude H (a+i+1))^2 ≤ (L*k)^2 at sq
        nlinarith only [sq,mul_nonneg (sq_nonneg L) pos.le]
      _ = _ := by simp [mul_comm]
  · calc
      _ ≤ ∑ i ∈ range n, C^2*weight (a+i) := by
        apply sum_le_sum
        intro i hi
        have nn : 0 ≤ magnitude H (a+i+1) := by unfold magnitude; positivity
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn (flat i (mem_range.mp hi)) 2)
          (by unfold weight; positivity)
      _ = _ := by rw [←mul_sum,width_total]

/-- A short signed-Möbius record to H+n and a global magnitude cap suffice.
Once the right side fits below sqrt(H+1), all choices of signs pass. -/
theorem two_caps (H n : ℕ) {L C : ℚ}
    (linear : ∀ k ∈ Ioc H (H+n), magnitude H k ≤ L*k)
    (cap : ∀ k, magnitude H k ≤ C) :
    (∑' i, (alignedCell H i : ℝ)) ≤ (L:ℝ)^2*n + (C:ℝ)^2/((H:ℝ)+n+1) := by
  have early : ∑ i ∈ range H, alignedCell H i = 0 := by
    apply sum_eq_zero
    intro i hi
    have le : i+1 ≤ H := by have := mem_range.mp hi; omega
    simp [alignedCell,magnitude,err,PrefixRigidity.base_fit H _ (Nat.succ_pos i) le,
      PrefixRigidity.base_fit (2*H) _ (Nat.succ_pos i) (by omega : i+1 ≤ 2*H)]
  have part := (block_bound H H n
    (fun i hi ↦ linear (H+i+1) (mem_Ioc.mpr ⟨by omega,by omega⟩)) (fun i _ ↦ cap (H+i+1))).trans (min_le_left _ _)
  have head : aligned H (H+n) ≤ L^2*n := by
    change ∑ i ∈ range (H+n), alignedCell H i ≤ _
    rw [sum_range_add,early,zero_add]
    exact part
  have castHead := (Rat.cast_le (K:=ℝ)).mpr head
  push_cast at castHead
  simpa only [Nat.cast_add] using (aligned_tail H (H+n) cap).trans (add_le_add_left castHead _)

end CleanPeaches.MertensEnvelope
