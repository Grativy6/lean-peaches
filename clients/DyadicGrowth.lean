import clients.PaidWindow
import clients.MinimumWindow
import Mathlib.Data.Nat.Sqrt

/-! # The dyadic midpoint requires a genuinely larger window

A positive proportion of the labels in the latter half of (H,2H] are squarefree.
Their exact half weights incur the transport price for labels past the old anchor. -/

namespace CleanPeaches.PaidWindow
open Finset ResidueRow MovingPair PrefixRigidity PrimeTurn
open scoped ArithmeticFunction.Moebius

private theorem multiples {l u d : ℕ} (le : l ≤ u) (hd : 0 < d) :
    (((Ioc l u).filter (fun k ↦ d ∣ k)).card : ℚ) ≤ ((u-l : ℕ):ℚ)/d+1 := by
  let f (s : Finset ℕ) := s.filter (fun k ↦ d ∣ k)
  have joined : f (Ioc 0 l) ∪ f (Ioc l u) = f (Ioc 0 u) := by
    ext k
    simp only [f,mem_union,mem_filter,mem_Ioc]
    by_cases small : k ≤ l <;> grind
  have dis : Disjoint (f (Ioc 0 l)) (f (Ioc l u)) := disjoint_left.mpr (fun k h1 h2 ↦
    (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp h1).1).2) (mem_Ioc.mp (mem_filter.mp h2).1).1)
  have total := card_union_of_disjoint dis
  rw [joined] at total
  rw [show (f (Ioc 0 u)).card = u/d from Nat.Ioc_filter_dvd_card_eq_div u d,
    show (f (Ioc 0 l)).card = l/d from Nat.Ioc_filter_dvd_card_eq_div l d] at total
  have bound := Nat.div_mul_le_self u d
  rw [total,Nat.add_mul] at bound
  have part := Nat.div_add_mod l d
  rw [Nat.mul_comm d (l/d)] at part
  have remainder := Nat.mod_lt l hd
  have pay : (f (Ioc l u)).card*d ≤ u-l+d := by omega
  have pos : 0 < (d : ℚ) := Nat.cast_pos.mpr hd
  rw [show ((u-l : ℕ):ℚ)/d+1 = (((u-l : ℕ):ℚ)+d)/d by field_simp]
  apply (le_div_iff₀ pos).2
  exact_mod_cast pay

set_option maxHeartbeats 800000 in
/-- Count squarefree integers in an interval by discarding multiples of squares,
with one endpoint-rounding allowance per possible square root. -/
theorem interval_squarefree {l u : ℕ} (le : l ≤ u) :
    ((u-l : ℕ) : ℚ)/4 - u.sqrt ≤ (((Ioc l u).filter Squarefree).card : ℚ) := by
  let bad := (Ioc l u).filter (fun d ↦ ¬Squarefree d)
  let mult (i : ℕ) := (Ioc l u).filter (fun d ↦ (i+2)^2 ∣ d)
  have cover : bad ⊆ (range u.sqrt).biUnion mult := by
    intro d hd
    obtain ⟨bounds,ns⟩ := mem_filter.mp hd
    obtain ⟨lower,upper⟩ := mem_Ioc.mp bounds
    rw [Nat.squarefree_iff_prime_squarefree] at ns
    push Not at ns
    obtain ⟨p,hp,div⟩ := ns
    have ps : p ≤ u.sqrt := Nat.le_sqrt'.2 ((Nat.le_of_dvd (by omega : 0 < d)
      (show p^2 ∣ d by simpa only [pow_two] using div)).trans upper)
    have two := hp.two_le
    refine mem_biUnion.mpr ⟨p-2,mem_range.mpr (by omega),mem_filter.mpr ⟨bounds,?_⟩⟩
    simpa only [Nat.sub_add_cancel two,pow_two] using div
  have upper : (bad.card : ℚ) ≤ ((u-l : ℕ):ℚ)*(3/4)+u.sqrt := calc
    _ ≤ ∑ i ∈ range u.sqrt, ((mult i).card : ℚ) := by
      have n : bad.card ≤ ∑ i ∈ range u.sqrt, (mult i).card :=
        (card_le_card cover).trans card_biUnion_le
      exact_mod_cast n
    _ ≤ ∑ i ∈ range u.sqrt, (((u-l : ℕ):ℚ)*(1/((i : ℚ)+2)^2)+1) := by
      apply sum_le_sum
      intro i _
      have count := multiples (d := (i+2)^2) le (by positivity)
      have denom : (((i+2)^2 : ℕ):ℚ) = ((i : ℚ)+2)^2 := by norm_cast
      change ((mult i).card : ℚ) ≤ ((u-l : ℕ):ℚ) / (((i+2)^2 : ℕ):ℚ) + 1 at count
      rw [denom] at count
      simpa only [mul_one_div] using count
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum]
      simpa using add_le_add_left (mul_le_mul_of_nonneg_left (reciprocal_squares u.sqrt)
        (by positivity : (0:ℚ) ≤ (u-l : ℕ))) (u.sqrt : ℚ)
  have card : ((Ioc l u).filter Squarefree).card + bad.card = u-l := by
    simp only [bad,card_filter_add_card_filter_not,Nat.card_Ioc]
  have identity : (((Ioc l u).filter Squarefree).card : ℚ) + bad.card = ((u-l : ℕ):ℚ) := by
    exact_mod_cast card
  linarith only [identity,upper]

private theorem midpoint_coeff (r s : ResidueRow) (d : ℕ) :
    (midpoint r s).coeff d = (r.coeff d+s.coeff d)/2 := by
  by_cases h : d ∈ r.support ∪ s.support
  · change (if _ : d ∈ r.support ∪ s.support then (r.coeff d+1*s.coeff d)/2 else 0) = _
    rw [dite_eq_left h,one_mul]
  · have hr : d ∉ r.support := fun hd ↦ h (mem_union_left _ hd)
    have hs : d ∉ s.support := fun hd ↦ h (mem_union_right _ hd)
    simp [coeff,midpoint,addScaled,h,hr,hs]

private theorem high_coeff {H d : ℕ} (newLabel : H+1 < d) (inBand : d ≤ 2*H) :
    (dyadic H).coeff d = -(μ d : ℚ)/2 := by
  have out : d ∉ (base H).support := fun h ↦ (not_lt_of_ge (mem_Icc.mp h).2) newLabel
  have inside : d ∈ (base (2*H)).support := mem_Icc.mpr ⟨by omega,inBand.trans (Nat.le_succ _)⟩
  rw [dyadic,midpoint_coeff,show (base H).coeff d=0 by simp [coeff,out],zero_add,coeff,dite_eq_left inside]
  change (if d=1 then 0 else if d=2*H+1 then _ else -(μ d : ℚ))/2 = _
  rw [ite_eq_right (by omega : d≠1),ite_eq_right (by omega : d≠2*H+1)]

private def highLabels (H : ℕ) := (Ioc (H+H/2) (2*H)).filter Squarefree

private theorem price_high_labels {H : ℕ} (large : 4 ≤ H) :
    ((highLabels H).card : ℚ)/12 ≤ (dyadic H).amplitude-(base H).amplitude := by
  let S := highLabels H
  have subset : S ⊆ extras (dyadic H) H := by
    intro d hd
    have hv := mem_Ioc.mp (mem_filter.mp hd).1
    refine mem_filter.mpr ⟨mem_union_right _ (mem_Icc.mpr ⟨by omega,by omega⟩),by omega⟩
  have price (d : ℕ) (hd : d ∈ S) : (1/12 : ℚ) ≤
      ((d : ℚ)-((H+1 : ℕ):ℚ)) * |(dyadic H).coeff d/d| := by
    have hv := mem_Ioc.mp (mem_filter.mp hd).1
    have dp : 0 < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
    have boundary : (6:ℚ)*((H+1 : ℕ):ℚ) ≤ 5*d := by
      exact_mod_cast (show 6*(H+1) ≤ 5*d by omega)
    push_cast at boundary
    rw [high_coeff (by omega) hv.2,abs_div,abs_div,abs_neg,abs_of_pos dp,
      ←Int.cast_abs,ArithmeticFunction.abs_moebius_eq_one_of_squarefree (mem_filter.mp hd).2]
    norm_num
    field_simp
    linarith only [boundary]
  have toll : (∑ _d ∈ S, (1/12 : ℚ)) ≤ transport (dyadic H) H := calc
    _ ≤ ∑ d ∈ S, ((d : ℚ)-((H+1 : ℕ):ℚ))*|(dyadic H).coeff d/d| := sum_le_sum price
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset (fun d hd _ ↦ mul_nonneg
      (sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp hd).2.le)) (abs_nonneg _))
  have mass := excess_price (show 0 < H by omega) (dyadic_fits H)
  simp only [sum_const,nsmul_eq_mul] at toll
  change (S.card : ℚ)/12 ≤ _
  linarith only [toll,mass,abs_nonneg ((dyadic H).coeff 1)]

/-- The half-weight at each new squarefree label near 2H forces a total amplitude
increase of at least H/192. This estimate uses no prime number theorem. -/
theorem amplitude_growth {H : ℕ} (large : 512 ≤ H) :
    (H : ℚ)/192 ≤ (dyadic H).amplitude-(base H).amplitude := by
  let S := (Ioc (H+H/2) (2*H)).filter Squarefree
  have half : H ≤ 2*(2*H-(H+H/2)) := by omega
  have sq : (((2*H).sqrt : ℚ))^2 ≤ 2*H := by exact_mod_cast Nat.sqrt_le' (2*H)
  have high : (512 : ℚ) ≤ H := by exact_mod_cast large
  have smallRoot : ((2*H).sqrt : ℚ) ≤ H/16 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [sq,mul_nonneg (Nat.cast_nonneg H : (0 : ℚ) ≤ H) (sub_nonneg.mpr high)]
  have ct := interval_squarefree (l := H+H/2) (u := 2*H) (by omega)
  have ctS : (H : ℚ)/16 ≤ S.card := by
    change (H : ℚ)/16 ≤ (((Ioc (H+H/2) (2*H)).filter Squarefree).card : ℚ)
    have gap : (H : ℚ) ≤ 2*((2*H-(H+H/2) : ℕ):ℚ) := by exact_mod_cast half
    linarith only [ct,gap,smallRoot]
  have toll := price_high_labels (show 4 ≤ H by omega)
  change (S.card : ℚ)/12 ≤ _ at toll
  linarith only [ctS,toll]

/-- This fixed family buys quadratically many extra cells for all sufficiently
large cutoffs. The conclusion concerns window growth; payback is tested separately. -/
theorem window_growth {H : ℕ} (large : 512 ≤ H) :
    (H : ℚ)^2/384 < ((dyadic H).window H : ℚ)-((base H).window H : ℚ)+1 := by
  let A := (base H).amplitude
  let R := (dyadic H).amplitude
  have positive : 0 < H := by omega
  have count := MinimumWindow.count_le_amplitude positive
  have gain : (H : ℚ)/192 ≤ R-A := amplitude_growth large
  have order : A ≤ R := minimum_amplitude positive (dyadic_fits H)
  have total : (H : ℚ)/2 ≤ R+A := by change (H : ℚ) ≤ 4*A at count; linarith only [count,order]
  have product := mul_le_mul gain total (by positivity) (sub_nonneg.mpr order)
  have high : R^2 ≤ ((dyadic H).window H : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have low : ((base H).window H : ℚ) < A^2 + 1 := by
    rw [MinimumWindow.base_ceiling positive]; exact Nat.ceil_lt_add_one (sq_nonneg _)
  nlinarith only [product,high,low]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem initial_windows : ∀ h : Fin 24, 0 < h.val →
    (base h.val).window h.val < (dyadic h.val).window h.val := by decide +kernel

private def witnesses : List ℕ := [47, 61, 79, 103, 137, 181, 241, 317, 421, 557, 743, 991]

set_option maxRecDepth 10000 in
private theorem middle_witnesses : ∀ h : Fin 512, 24 ≤ h.val →
    (witnesses.any fun d ↦ decide (h.val+h.val/2 < d ∧ d ≤ 2*h.val ∧ Squarefree d)) = true := by
  decide +kernel

/-- The fixed turn strictly expands the row's own window at every positive cutoff.
Whether the subsequent saving pays this expense is a separate inequality. -/
theorem always_expands {H : ℕ} (hH : 0 < H) : (base H).window H < (dyadic H).window H := by
  by_cases large : 512 ≤ H
  · have h := window_growth large
    have five : (512 : ℚ) ≤ H := by exact_mod_cast large
    have sq := pow_le_pow_left₀ (by decide : (0:ℚ) ≤ 512) five 2
    exact_mod_cast (show ((base H).window H : ℚ) < ((dyadic H).window H : ℚ) by nlinarith only [h,sq])
  by_cases small : H < 24
  · exact initial_windows ⟨H,small⟩ hH
  have threshold : 24 ≤ H := by omega
  have pick := middle_witnesses ⟨H,by omega⟩ threshold
  obtain ⟨d,_,good⟩ := List.any_eq_true.mp pick
  obtain ⟨lo,hi,sf⟩ := of_decide_eq_true good
  have present : d ∈ highLabels H := mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,sf⟩
  have count : (1 : ℚ) ≤ ((highLabels H).card : ℚ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨d,present⟩)
  let A := (base H).amplitude
  let R := (dyadic H).amplitude
  have toll := price_high_labels (show 4 ≤ H by omega)
  have delta : (1/12 : ℚ) ≤ R-A := by linarith only [toll,count]
  have floorA := MinimumWindow.count_le_amplitude hH
  have h24 : (24 : ℚ) ≤ H := by exact_mod_cast (show 24 ≤ H by omega)
  have total : (12 : ℚ) ≤ R+A := by
    change (H : ℚ) ≤ 4*A at floorA
    linarith only [delta,floorA,h24]
  have prod := mul_le_mul delta total (by decide : (0 : ℚ) ≤ 12) (by linarith only [delta])
  have high : R^2 ≤ ((dyadic H).window H : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have low : ((base H).window H : ℚ) < A^2+1 := by
    rw [MinimumWindow.base_ceiling hH]; exact Nat.ceil_lt_add_one (sq_nonneg _)
  exact_mod_cast (show ((base H).window H : ℚ) < ((dyadic H).window H : ℚ) by nlinarith only [prod,high,low])

end CleanPeaches.PaidWindow
