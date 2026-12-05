import clients.MovingPair

/-! # What the exact prefix forces in every residue row

Equality of the first H readings determines every physical weight at labels
2 through H. The neutral label 1 is a gauge. Among all ways to pay the
remaining slope, the original H+1 label has the lowest amplitude. -/

namespace CleanPeaches.PrefixRigidity
open Finset ResidueRow MovingPair

def slope (r : ResidueRow) : ℚ := ∑ d, r.weight d / (d.val : ℚ)

private theorem lift_sum (r : ResidueRow) (f : ℕ → ℚ → ℚ) (zero : ∀ d, f d 0 = 0)
    {U : Finset ℕ} (covers : r.support ⊆ U) :
    (∑ d : ↥r.support, f d.val (r.weight d)) = ∑ d ∈ U, f d (r.coeff d) := by
  calc
    _ = ∑ d : ↥r.support, f d.val (r.coeff d.val) := by
      apply sum_congr rfl; intro d _; simp [coeff,d.property]
    _ = ∑ d ∈ r.support, f d (r.coeff d) := sum_coe_sort r.support (fun i ↦ f i (r.coeff i))
    _ = _ := sum_subset covers (fun i _ hi ↦ by simp [coeff,hi,zero])

private theorem value_zero (r : ResidueRow) : r.value 0 = 0 := by simp [value,rowSum]

/-- Every label contributes its slope to a one-address jump. Every divisor of
the new address also contributes a wrap, subtracting its whole weight. -/
theorem jump (r : ResidueRow) (k : ℕ) :
    r.value (k+1)-r.value k = slope r - ∑ d ∈ (k+1).divisors, r.coeff d := by
  let U := r.support ∪ (k+1).divisors
  have lift : slope r = ∑ d ∈ U, r.coeff d/d :=
    lift_sum r (fun d x ↦ x/d) (by simp) subset_union_left
  have included : U.filter (fun d ↦ d ∣ k+1) = (k+1).divisors := by
    ext d
    simp [U,Nat.mem_divisors]
    exact Or.inr
  have divisors : (∑ d ∈ U, if d ∣ k+1 then r.coeff d else 0) = ∑ d ∈ (k+1).divisors, r.coeff d := by
    rw [←sum_filter,included]
  rw [r.value_eq_sum_over (k+1) (s := U) subset_union_left,
    r.value_eq_sum_over k (s := U) subset_union_left,lift,←divisors,←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  by_cases hd : d = 0
  · subst d
    have out : 0 ∉ r.support := fun h ↦ (Nat.lt_irrefl 0) (r.positive 0 h)
    simp [coeff,out]
  have dp : 0 < (d : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have form (n : ℕ) : ((n%d : ℕ):ℚ)/d = (n : ℚ)/d - ((n/d : ℕ):ℚ) := by
    have h : ((n%d : ℕ):ℚ)+(d : ℚ)*((n/d : ℕ):ℚ)=n := by exact_mod_cast Nat.mod_add_div n d
    field_simp
    linarith only [h]
  rw [form,form]
  by_cases divides : d ∣ k+1
  · rw [ite_eq_left divides,Nat.succ_div_of_dvd divides]
    push_cast
    field_simp
    ring
  · rw [ite_eq_right divides,Nat.succ_div_of_not_dvd divides]
    push_cast
    field_simp
    ring

private theorem prefix_eq {r s : ResidueRow} {H k : ℕ} (hr : r.FitsThrough H) (hs : s.FitsThrough H)
    (hk : k ≤ H) : r.value k = s.value k := by
  rcases Nat.eq_zero_or_pos k with h|h
  · simp [h,value_zero]
  · exact (hr k h hk).trans (hs k h hk).symm

private theorem divisor_gap {r s : ResidueRow} {H n : ℕ} (hr : r.FitsThrough H)
    (hs : s.FitsThrough H) (hn : 0 < n) (within : n ≤ H) :
    ∑ d ∈ n.divisors, (r.coeff d-s.coeff d) = slope r-slope s := by
  have prev : n-1+1=n := Nat.sub_add_cancel hn
  have xr := jump r (n-1)
  have xs := jump s (n-1)
  rw [prev,prefix_eq hr hs within,prefix_eq hr hs (by omega : n-1≤H)] at xr
  rw [prev] at xs
  rw [sum_sub_distrib]
  linarith only [xr,xs]

/-- Changing the unused weight at label 1 changes the slope by exactly that weight. -/
theorem slope_gap {r s : ResidueRow} {H : ℕ} (hH : 0 < H) (hr : r.FitsThrough H) (hs : s.FitsThrough H) :
    slope r-slope s = r.coeff 1-s.coeff 1 := by
  simpa only [Nat.divisors_one,sum_singleton] using (divisor_gap hr hs (Nat.succ_pos 0) hH).symm

/-- Any two rows with the same exact prefix have identical weights at every
occupied or unoccupied label from 2 through H. -/
theorem forced {r s : ResidueRow} {H d : ℕ} (hr : r.FitsThrough H) (hs : s.FitsThrough H)
    (two : 2 ≤ d) (within : d ≤ H) : r.coeff d = s.coeff d := by
  let gap (j : ℕ) := r.coeff j-s.coeff j
  have hH : 0 < H := by omega
  have sums (n : ℕ) (hn : 0 < n) (h : n ≤ H) : ∑ j ∈ n.divisors, gap j = gap 1 :=
    (divisor_gap hr hs hn h).trans (slope_gap hH hr hs)
  have inductiveGap (n : ℕ) : 2 ≤ n → n ≤ H → gap n = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro lo hi
      have pos : 0 < n := by omega
      have self : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,pos.ne'⟩
      have first : 1 ∈ n.divisors.erase n := mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨one_dvd _,pos.ne'⟩⟩
      have rest : ∑ j ∈ n.divisors.erase n, gap j = gap 1 := by
        apply sum_eq_single 1
        · intro j hj ne
          obtain ⟨other,dv⟩ := mem_erase.mp hj
          have divides := (Nat.mem_divisors.mp dv).1
          have jpos := Nat.pos_of_dvd_of_pos divides pos
          have le := Nat.le_of_dvd pos divides
          exact ih j (by omega) (by omega) (by omega)
        · exact fun missing ↦ (missing first).elim
      have total := sum_erase_add n.divisors gap self
      rw [rest,sums n pos hi] at total
      linarith only [total]
  exact sub_eq_zero.mp (inductiveGap d two within)

/-- The row's labels above the original correcting label. -/
def extras (r : ResidueRow) (H : ℕ) := r.support.filter (H+1 < ·)

private theorem split_sum {H : ℕ} (hH : 0 < H) (r : ResidueRow) (f : ℕ → ℚ → ℚ)
    (zero : ∀ d, f d 0 = 0) :
    (∑ d : ↥r.support, f d.val (r.weight d)) =
      f 1 (r.coeff 1) + (∑ d ∈ Icc 2 H, f d (r.coeff d)) +
        f (H+1) (r.coeff (H+1)) + ∑ d ∈ extras r H, f d (r.coeff d) := by
  let L := Icc 1 (H+1)
  let T := extras r H
  have covers : r.support ⊆ L ∪ T := by
    intro d hd
    have pos := r.positive d hd
    by_cases le : d ≤ H+1
    · exact mem_union_left _ (mem_Icc.mpr ⟨pos,le⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hd,by omega⟩)
  have dis : Disjoint L T := disjoint_left.mpr fun i hi h ↦
    (not_lt_of_ge (mem_Icc.mp hi).2) (mem_filter.mp h).2
  have apart : L = insert 1 (insert (H+1) (Icc 2 H)) := by
    ext d; simp only [L,mem_Icc,mem_insert]; omega
  have notTop : H+1 ∉ Icc 2 H := by simp
  have notOne : 1 ∉ insert (H+1) (Icc 2 H) := by simp [hH.ne']
  rw [lift_sum r f zero covers,sum_union dis,apart,sum_insert notOne,sum_insert notTop]
  dsimp only [T]
  ring

private theorem no_extras (H : ℕ) : extras (base H) H = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨small,big⟩ := mem_filter.mp hd
  exact (not_lt_of_ge (mem_Icc.mp small).2) big

private theorem neutral (H : ℕ) : (base H).coeff 1 = 0 := by
  simp [coeff,base,FirstPower.balancedPrefix]

/-- The normalized baseline keeps its exact prefix. -/
theorem base_fit (H : ℕ) : (base H).FitsThrough H := fun k hk le ↦
  (base_value H k).trans (FirstPower.fits H k hk le)

private theorem low_eq {r : ResidueRow} {H : ℕ} (fit : r.FitsThrough H) (f : ℕ → ℚ → ℚ) :
    ∑ d ∈ Icc 2 H, f d (r.coeff d) = ∑ d ∈ Icc 2 H, f d ((base H).coeff d) := by
  apply sum_congr rfl; intro d hd
  rw [forced fit (base_fit H) (mem_Icc.mp hd).1 (mem_Icc.mp hd).2]

/-- All new signed slopes together must replace the original anchor weight. -/
theorem balance {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H) :
    (base H).coeff (H+1) = r.coeff (H+1) +
      ∑ d ∈ extras r H, ((H+1 : ℕ) : ℚ) * (r.coeff d / d) := by
  let b := base H
  have left := split_sum hH r (fun d w ↦ w/d) (by simp)
  have right := split_sum hH b (fun d w ↦ w/d) (by simp)
  change slope r = _ at left
  change slope b = _ at right
  have eq := slope_gap hH fit (base_fit H)
  rw [left,right,no_extras,sum_empty,neutral,Nat.cast_one,div_one,div_one,
    low_eq fit (fun d w ↦ w/d)] at eq
  rw [←mul_sum]
  have pos : (0 : ℚ) < ((H+1 : ℕ) : ℚ) := by positivity
  field_simp at eq
  linarith only [eq]

/-- The extra slope at label d pays at least d−(H+1) per unit of its magnitude,
even if its weight is completely funded by withdrawing from the original anchor. -/
def transport (r : ResidueRow) (H : ℕ) : ℚ :=
  ∑ d ∈ extras r H, ((d : ℚ)-((H+1 : ℕ):ℚ)) * |r.coeff d/d|

private theorem transport_nonneg (r : ResidueRow) (H : ℕ) : 0 ≤ transport r H := by
  apply sum_nonneg
  intro d hd
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp hd).2.le)) (abs_nonneg _)

/-- The only amplitude changes still available after an exact prefix occur at the
neutral label, the old anchor, or labels beyond it. -/
theorem amplitude_difference {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H) :
    r.amplitude-(base H).amplitude = |r.coeff 1| +
      (|r.coeff (H+1)| - |(base H).coeff (H+1)|) + ∑ d ∈ extras r H, |r.coeff d| := by
  let b := H+1
  have book (s : ResidueRow) : s.amplitude = 1 + (|s.coeff 1| +
      (∑ d ∈ Icc 2 H, |s.coeff d|) + |s.coeff b| + ∑ d ∈ extras s H, |s.coeff d|) :=
    congrArg (fun z : ℚ ↦ 1+z) (split_sum hH s (fun _ w ↦ |w|) (by simp))
  rw [book r,book (base H),no_extras,sum_empty,neutral,abs_zero,low_eq fit (fun _ w ↦ |w|)]
  dsimp only [b]
  ring

/-- The balanced row minimizes amplitude over all finite rational rows fitting this
prefix. This stronger inequality prices both the neutral label and every new far label. -/
theorem excess_price {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H) :
    |r.coeff 1| + transport r H ≤ r.amplitude-(base H).amplitude := by
  let b := H+1
  let U := extras r H
  have bpos : 0 < (b : ℚ) := by dsimp [b]; positivity
  have anchor : |(base H).coeff b| ≤ |r.coeff b| + ∑ d ∈ U, (b : ℚ)*|r.coeff d/d| := calc
    _ = |r.coeff b + ∑ d ∈ U, (b : ℚ)*(r.coeff d/d)| := congrArg abs (balance hH fit)
    _ ≤ |r.coeff b| + |∑ d ∈ U, (b : ℚ)*(r.coeff d/d)| := abs_add_le ..
    _ ≤ _ := by
      apply add_le_add_right
      simpa only [abs_mul, abs_of_pos bpos] using abs_sum_le_sum_abs (fun d ↦ (b : ℚ)*(r.coeff d/d)) U
  have toll : transport r H = (∑ d ∈ U, |r.coeff d|) - ∑ d ∈ U, (b : ℚ)*|r.coeff d/d| := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    have pos : 0 < (d : ℚ) := Nat.cast_pos.mpr (r.positive d (mem_filter.mp hd).1)
    change ((d : ℚ)-b)*|r.coeff d/d| = _
    rw [abs_div,abs_of_pos pos]
    field_simp
  rw [amplitude_difference hH fit,toll]
  dsimp only [b,U] at *
  linarith only [anchor]

theorem minimum_amplitude {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H) :
    (base H).amplitude ≤ r.amplitude := by
  linarith only [excess_price hH fit,abs_nonneg (r.coeff 1),transport_nonneg r H]

theorem minimum_window {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H) :
    (base H).window H ≤ r.window H :=
  max_le_max_left H (Nat.ceil_mono (pow_le_pow_left₀ (by unfold amplitude; positivity)
    (minimum_amplitude hH fit) 2))

/-- After an exact prefix, all remaining freedom is a signed redistribution
from the anchor H+1. Each displayed term is zero throughout the prefix. -/
theorem reading_difference {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H) (k : ℕ) :
    r.value k - (base H).value k = ∑ d ∈ extras r H,
      (r.coeff d/d) * (((k%d : ℕ):ℚ)-((k%(H+1) : ℕ):ℚ)) := by
  let b := H+1
  let Y (d : ℕ) : ℚ := (k%d : ℕ)
  let U := extras r H
  have bp : 0 < (b : ℚ) := by dsimp [b]; positivity
  have readout (s : ResidueRow) : s.value k = (∑ d ∈ Icc 2 H, s.coeff d*(Y d/d)) +
      s.coeff b*(Y b/b) + ∑ d ∈ extras s H, s.coeff d*(Y d/d) := by
    have z := split_sum hH s (fun d w ↦ w*(Y d/d)) (by simp)
    change s.value k = _ at z
    simpa only [Y,Nat.mod_one,Nat.cast_zero,zero_div,mul_zero,zero_add,b] using z
  have spread : (∑ d ∈ U, (r.coeff d/d)*(Y d-Y b)) =
      (∑ d ∈ U, r.coeff d*(Y d/d)) - (∑ d ∈ U, r.coeff d/d)*Y b := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ←sum_mul]
    congr 1; apply sum_congr rfl; intro d _; ring
  change _ = ∑ d ∈ U, (r.coeff d/d)*(Y d-Y b)
  rw [spread,readout,readout,no_extras,sum_empty,low_eq fit (fun d w ↦ w*(Y d/d))]
  have anchor : (base H).coeff b = r.coeff b + (b : ℚ)*(∑ d ∈ U, r.coeff d/d) := by
    simpa only [mul_sum] using balance hH fit
  rw [anchor]
  field_simp
  ring

/-- A change anywhere on the board costs amplitude. The coefficient H+1 reflects
the largest displacement per unit of extra amplitude available just beyond the anchor. -/
theorem reading_price {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H) (k : ℕ) :
    |r.value k-(base H).value k| ≤ ((H+1 : ℕ):ℚ)*(r.amplitude-(base H).amplitude) := by
  let b := H+1
  let U := extras r H
  have bp : 0 < b := Nat.succ_pos H
  have atLabel (d : ℕ) (hd : d ∈ U) :
      |((k%d : ℕ):ℚ)-((k%b : ℕ):ℚ)| ≤ (b : ℚ)*((d : ℚ)-b) := by
    have above : b < d := (mem_filter.mp hd).2
    have h1 : ((k%d : ℕ):ℚ)+1 ≤ d := by exact_mod_cast (Nat.mod_lt k (bp.trans above))
    have h2 : ((k%b : ℕ):ℚ)+1 ≤ b := by exact_mod_cast Nat.mod_lt k bp
    have room : (1 : ℚ) ≤ (d : ℚ)-b := by
      have h : (b : ℚ)+1 ≤ d := by exact_mod_cast (show b+1 ≤ d from above)
      linarith only [h]
    have one : (1 : ℚ) ≤ b := by exact_mod_cast bp
    have cap : (d : ℚ)-1 ≤ b*((d : ℚ)-b) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr room)]
    rw [abs_le]
    constructor <;> linarith only [h1,h2,cap,one,room,Nat.cast_nonneg (α := ℚ) (k%d),
      Nat.cast_nonneg (α := ℚ) (k%b)]
  have raw : |r.value k-(base H).value k| ≤ (b : ℚ)*transport r H := by
    rw [reading_difference hH fit]
    apply (abs_sum_le_sum_abs ..).trans
    unfold transport
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (atLabel d hd) (abs_nonneg _)).trans_eq (by ring)
  exact raw.trans (mul_le_mul_of_nonneg_left (by linarith only [excess_price hH fit,abs_nonneg (r.coeff 1)])
    (Nat.cast_nonneg b))

/-- Equal minimum amplitude forces the same physical weights at every label;
padding the finite support with zeros is immaterial. -/
theorem unique_minimum {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H)
    (equal : r.amplitude = (base H).amplitude) (d : ℕ) : r.coeff d = (base H).coeff d := by
  have upper := excess_price hH fit
  rw [equal,sub_self] at upper
  have nonneg := transport_nonneg r H
  have tr : transport r H = 0 := by linarith only [upper,nonneg,abs_nonneg (r.coeff 1)]
  have unit : r.coeff 1 = 0 := abs_eq_zero.mp (by linarith only [upper,nonneg,abs_nonneg (r.coeff 1)])
  have far (j : ℕ) (hj : H+1 < j) : r.coeff j = 0 := by
    by_cases inside : j ∈ r.support
    · have mem : j ∈ extras r H := mem_filter.mpr ⟨inside,hj⟩
      have point := single_le_sum (s := extras r H)
        (f := fun i : ℕ ↦ ((i : ℚ)-((H+1 : ℕ):ℚ))*|r.coeff i/i|)
        (fun i hi ↦ mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp hi).2.le)) (abs_nonneg _)) mem
      change ((j : ℚ)-((H+1 : ℕ):ℚ))*|r.coeff j/j| ≤ transport r H at point
      rw [tr] at point
      have gap : 0 < (j : ℚ)-((H+1 : ℕ):ℚ) := sub_pos.mpr (by exact_mod_cast hj)
      have z : r.coeff j/(j : ℚ) = 0 := abs_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right point gap) (abs_nonneg _))
      exact (div_eq_zero_iff.mp z).resolve_right (Nat.cast_ne_zero.mpr (by omega))
    · simp [coeff,inside]
  by_cases above : H+1 < d
  · have out : d ∉ (base H).support := fun hd ↦ (not_lt_of_ge (mem_Icc.mp hd).2) above
    rw [far _ above]
    simp [coeff,out]
  by_cases top : d=H+1
  · subst d
    rw [balance hH fit,show (∑ i ∈ extras r H, ((H+1 : ℕ):ℚ)*(r.coeff i/i))=0 by
      apply sum_eq_zero; intro i hi; rw [far _ (mem_filter.mp hi).2,zero_div,mul_zero],add_zero]
  by_cases one : d=1
  · simpa only [one,neutral] using unit
  by_cases zero : d=0
  · subst d
    have a : 0 ∉ r.support := fun h ↦ (Nat.lt_irrefl 0) (r.positive _ h)
    have b : 0 ∉ (base H).support := fun h ↦ (Nat.lt_irrefl 0) ((base H).positive _ h)
    simp [coeff,a,b]
  exact forced fit (base_fit H) (by omega) (by omega)

end CleanPeaches.PrefixRigidity
