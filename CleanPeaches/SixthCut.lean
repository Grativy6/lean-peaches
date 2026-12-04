module

public import CleanPeaches.FiniteWindow
import Mathlib.Tactic

/-! An exact whole-tail test at cutoff six. Moving by -1 on the line from the
sixth balanced Möbius row to the seventh lowers its energy. The tail is enclosed
analytically after 128 cells; the periodic bound is checked at all 840 residues. -/
@[expose] public section
noncomputable section
namespace CleanPeaches.SixthCut
open Finset Filter
open scoped Topology

def labels : Finset ℕ := {2,3,5,6,7,8}
def coeff (t : ℚ) : ℕ → ℚ
  | 2 | 3 | 5 => 1
  | 6 => -1
  | 7 => 14/15+t/15
  | 8 => -8*t/105
  | _ => 0

def row (t : ℚ) : ResidueRow where
  support := labels
  positive d hd := by simp [labels] at hd; omega
  weight d := coeff t d.val

def start (k : ℕ) : ℚ :=
  ((k%2 : ℕ) : ℚ)/2 + ((k%3 : ℕ) : ℚ)/3 + ((k%5 : ℕ) : ℚ)/5 -
  ((k%6 : ℕ) : ℚ)/6 + 2*((k%7 : ℕ) : ℚ)/15
def step (k : ℕ) : ℚ := (((k%7 : ℕ) : ℚ) - ((k%8 : ℕ) : ℚ))/105

theorem reading (t : ℚ) (k : ℕ) : (row t).value k = start k+t*step k := by
  let term (d : ℕ) := coeff t d * (((k%d : ℕ) : ℚ)/d)
  change (∑ d : ↥labels, term d.val) = _
  rw [sum_coe_sort]
  norm_num [labels,term,coeff,start,step]
  ring

theorem fits (t : ℚ) : (row t).FitsThrough 6 := by
  intro k pos bound
  rw [reading]
  interval_cases k <;> norm_num [start,step]

def gainNumerator (k : ℕ) : ℤ :=
  let e : ℤ := 30-15*((k%2:ℕ):ℤ)-10*((k%3:ℕ):ℤ)-6*((k%5:ℕ):ℤ)+
    5*((k%6:ℕ):ℤ)-4*((k%7:ℕ):ℤ)
  let d : ℤ := ((k%7:ℕ):ℤ)-((k%8:ℕ):ℤ)
  show ℤ from (-7)*e*d-d^2

-- Explicit casts are important: both subtractions above are signed.
theorem gain_period (k : ℕ) : gainNumerator (k%840) = gainNumerator k := by
  simp only [gainNumerator, Nat.mod_mod_of_dvd k (by decide : 2∣840),
    Nat.mod_mod_of_dvd k (by decide : 3∣840), Nat.mod_mod_of_dvd k (by decide : 5∣840),
    Nat.mod_mod_of_dvd k (by decide : 6∣840), Nat.mod_mod_of_dvd k (by decide : 7∣840),
    Nat.mod_mod_of_dvd k (by decide : 8∣840)]

theorem gain_lower (k : ℕ) : -795 ≤ gainNumerator k := by
  have table : ∀ j : Fin 840, -795 ≤ gainNumerator j.val := by decide +kernel
  rw [← gain_period k]
  exact table ⟨k%840, Nat.mod_lt _ (by decide)⟩

def charge (i : ℕ) : ℚ :=
  (gainNumerator (i+1) : ℚ)/(11025*((i:ℚ)+1)*((i:ℚ)+2))

theorem gain_cell (i : ℕ) : (row 0).cellCharge i - (row (-1)).cellCharge i = charge i := by
  unfold ResidueRow.cellCharge charge
  rw [reading,reading]
  simp only [start,step,gainNumerator]
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_pow]
  field_simp
  ring

/-- A strict improvement of more than one ten-thousandth in the energy over all cells. -/
theorem reverse_improves : (row (-1)).energy + 1/10000 < (row 0).energy := by
  have total : HasSum (fun i ↦ (charge i : ℝ)) ((row 0).energy-(row (-1)).energy) := by
    apply ((row 0).hasSum_cellCharges.sub (row (-1)).hasSum_cellCharges).congr_fun
    intro i
    simpa only [Pi.sub_apply,← Rat.cast_sub] using (congrArg (fun q : ℚ ↦ (q : ℝ)) (gain_cell i)).symm
  have lower (i : ℕ) : -((795/11025)/(((i:ℝ)+1)*(i+2))) ≤ (charge i : ℝ) := by
    have h : -(795:ℝ) ≤ (gainNumerator (i+1) : ℝ) := by exact_mod_cast gain_lower (i+1)
    calc
      -((795/11025)/(((i:ℝ)+1)*(i+2))) = (-795:ℝ)/(11025*((i:ℝ)+1)*(i+2)) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)
      _ = (charge i : ℝ) := by simp [charge]
  have bound := tail_lower total lower 128
  have first : (1/10000 : ℚ) < (∑ i ∈ range 128, charge i) - (795/11025)/129 := by decide +kernel
  have firstR := (show (((1/10000 : ℚ) : ℝ)) < ↑((∑ i ∈ range 128, charge i) - (795/11025)/129) by exact_mod_cast first)
  push_cast at firstR
  norm_num at bound ⊢
  linarith

/-- The backwards setting beats every nonnegative setting at this cutoff.
Convexity is used on the actual cell charges, including the entire tail. -/
theorem reverse_beats_forward (t : ℚ) (ht : 0 ≤ t) :
    (row (-1)).energy + 1/10000 < (row t).energy := by
  have cell (i : ℕ) : (1+t)*(row 0).cellCharge i ≤
      t*(row (-1)).cellCharge i + (row t).cellCharge i := by
    unfold ResidueRow.cellCharge
    rw [reading,reading,reading]
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg ht (by linarith : 0 ≤ 1+t)) (sq_nonneg (step (i+1)))]
  have weighted : (1+(t:ℝ))*(row 0).energy ≤
      (t:ℝ)*(row (-1)).energy + (row t).energy := by
    apply hasSum_le _ ((row 0).hasSum_cellCharges.mul_left (1+(t:ℝ)))
      (((row (-1)).hasSum_cellCharges.mul_left (t:ℝ)).add (row t).hasSum_cellCharges)
    intro i
    change (1+(t:ℝ))*((row 0).cellCharge i : ℝ) ≤
      (t:ℝ)*((row (-1)).cellCharge i : ℝ) + ((row t).cellCharge i : ℝ)
    exact_mod_cast cell i
  have before : (row (-1)).energy ≤ (row 0).energy := by linarith [reverse_improves]
  have htR : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  apply reverse_improves.trans_le
  nlinarith only [weighted,mul_le_mul_of_nonneg_left before htR]

/-- One actual witness for every power at cutoff six. The unbounded cutoff
quantifier in FiniteWindowBudget remains essential. -/
theorem finite_witness (m : ℕ) : (row (-1)).FitsThrough 6 ∧
    (row (-1)).window 6 = 36 ∧ ((row (-1)).bill 6)^m ≤ 7 := by
  have window : (row (-1)).window 6 = 36 := by decide +kernel
  have cost : (row (-1)).bill 6 ≤ 1 := by
    unfold ResidueRow.bill
    rw [window]
    decide +kernel
  exact ⟨fits _,window,(pow_le_one₀ ((row (-1)).bill_nonneg 6) cost).trans (by norm_num)⟩

end CleanPeaches.SixthCut
