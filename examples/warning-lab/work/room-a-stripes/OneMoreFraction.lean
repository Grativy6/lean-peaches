import OneMoreCount

noncomputable section
namespace Stripes.OneMore
open RunMass Finset

variable {n N : ℕ}

def increment (n : ℕ) : ℝ := ∑ p ∈ Ico 3 n, (tally n p:ℝ)/2^depth n p
def through (N : ℕ) : ℝ := ∑ n ∈ range N, increment n
def total : ℝ := sSup (Set.range through)

theorem sum_index (N : ℕ) :
    through N=∑ i ∈ indices N, (tally i.fst i.snd:ℝ)/2^exponent i := by
  rw [indices,sum_sigma]
  rfl

theorem compare (n : ℕ) :
    RunMass.layer n ≤ increment n ∧ 6*increment n ≤ 7*RunMass.layer n := by
  unfold RunMass.layer increment term
  constructor
  · apply sum_le_sum
    intro p mem
    obtain ⟨low,hi⟩ := mem_Ico.mp mem
    exact div_le_div_of_nonneg_right (by exact_mod_cast (weight_bounds low hi).2.1) (by positivity)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro p mem
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨low,hi⟩ := mem_Ico.mp mem
  have bound : 6*tally n p ≤ 7*rate n p := by
    unfold tally
    have := (span low hi).2.2
    split <;> omega
  exact_mod_cast bound

theorem increasing : Monotone through := by
  apply monotone_nat_of_le_succ
  intro n
  rw [through,through,sum_range_succ]
  exact le_add_of_nonneg_right ((nonnegative n).trans (compare n).1)

theorem new_layer (large : 10 ≤ n) : through n < through (n+1) := by
  have old := later (by omega : 4 ≤ n)
  rw [subtotal,subtotal,sum_range_succ] at old
  rw [through,through,sum_range_succ]
  linarith only [old,(compare n).1]

theorem ratio (large : 10 ≤ n) : 8*tolerance (n+1) ≤ tolerance n := by
  have high : 4 ≤ 2^(n-2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n-2)
  have eq : 2^(n+1-2)=2^(n-2)*2 := by rw [← pow_succ,show n-2+1=n+1-2 by omega]
  unfold tolerance
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem upper_sum (large : 10 ≤ N) (m : ℕ) : through m ≤ through N+tolerance N := by
  rcases le_total m N with l|l
  · exact (increasing l).trans (le_add_of_nonneg_right (by unfold tolerance;positivity))
  have chain : through m+tolerance m ≤ through N+tolerance N := by
    induction m,l using Nat.le_induction with
    | base => exact le_rfl
    | succ i late ih =>
      apply le_trans _ ih
      rw [through,through,sum_range_succ]
      have enough := large.trans late
      linarith only [layer_bound enough,(compare i).2,ratio enough]
  exact (le_add_of_nonneg_right (by unfold tolerance;positivity : 0 ≤ tolerance m)).trans chain

theorem covered : BddAbove (Set.range through) := by
  refine ⟨through 10+tolerance 10,?_⟩
  rintro _ ⟨m,rfl⟩
  exact upper_sum le_rfl m

theorem bounds (large : 10 ≤ n) :
    through n < total ∧ total ≤ through n+tolerance n := by
  refine ⟨(new_layer large).trans_le (le_csSup covered (Set.mem_range_self _)),?_⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨m,rfl⟩
  exact upper_sum large m

def top : ℕ :=
  ∑ n ∈ range 10, ∑ p ∈ Ico 3 n, (if tabCount n p=4 then 4 else 7) * 2^(259-tabDepth n p)

def fraction : ℝ :=
  52342869971724201120037273883048921032837646075308907930492258865215248021639 / 2^259

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem exact_top : top=
  52342869971724201120037273883048921032837646075308907930492258865215248021639 := by
  decide +kernel

theorem first : through 10=fraction := by
  unfold fraction
  apply (eq_div_iff (by positivity : (2:ℝ)^259 ≠ 0)).mpr
  have common : through 10*2^259=(top:ℝ) := by
    rw [through,top,Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [increment,Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro j hj
    obtain ⟨low,high⟩ := mem_Ico.mp hj
    have short := mem_range.mp hi
    obtain ⟨d,c⟩ := measured low high (by omega)
    have fit : tabDepth i j ≤ 259 := tab_bounded ⟨i,short⟩ ⟨j,by omega⟩ low high
    rw [tally,d,c,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_mul_eq_mul_div]
    apply (div_eq_iff (by positivity)).mpr
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel fit]
  rw [common,exact_top]
  norm_num

theorem interval : fraction < total ∧ total ≤ fraction+1/2^256 := by
  have eq := bounds (by decide : 10 ≤ 10)
  rw [first] at eq
  exact eq

end Stripes.OneMore
