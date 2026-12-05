import clients.MovingPair
import clients.SignedTail

/-! # The two bills and the full energy viewed through the signed price

Use the original moving pair and the actual baseline coefficients. The leading
weight at label one restores the constant in 1 − the row's reading. -/

noncomputable section
namespace CleanPeaches.SignedWorksheet
open Finset MovingPair ResidueRow Turn
open PeriodicTail (width)

private def rawWeights (H : ℕ) : Weights := (List.range (H+1)).map (fun i ↦
  (i+1,(base H).coeff (i+1) / ((i : ℚ)+1)))

def weights (H : ℕ) : Weights := (1,1-weightSum (rawWeights H)) :: rawWeights H
def forecast (H : ℕ) : Price := price (H+3) (H+4) (weights H)

private theorem list_addresses (g : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map (fun i ↦ g (i+1))).sum = ∑ d ∈ Icc 1 n, g d := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,sum_Icc_succ_top (Nat.succ_pos n),ih]

private theorem raw_read (H k : ℕ) :
    ((rawWeights H).map (fun dc ↦ dc.2*residue dc.1 k)).sum = (base H).value k := by
  let g (d : ℕ) : ℚ := (base H).coeff d / d * residue d k
  have same : ((rawWeights H).map (fun dc ↦ dc.2*residue dc.1 k)).sum =
      ((List.range (H+1)).map (fun i ↦ g (i+1))).sum := by
    simp [rawWeights,List.map_map,Function.comp_def,g]
  rw [same,list_addresses,(base H).value_eq_sum_over k (s := Icc 1 (H+1)) (by rfl)]
  apply sum_congr rfl
  intro d _
  dsimp only [g,residue]
  ring

private theorem error_as_sum (cs : Weights) (k : ℕ) :
    errorAt k cs = weightSum cs - (cs.map (fun dc ↦ dc.2*residue dc.1 k)).sum := by
  induction cs with
  | nil => simp [errorAt,weightSum]
  | cons z rest ih => obtain ⟨d,c⟩ := z; simp [errorAt,weightSum,ih]; ring

theorem error_exact (H k : ℕ) : errorAt k (weights H) = 1 - (base H).value k := by
  rw [weights,errorAt,show residue 1 k = 0 by simp only [residue,Nat.mod_one,Nat.cast_zero],sub_zero,mul_one,
    error_as_sum,raw_read]
  ring

private theorem positive_labels (H : ℕ) (v : ℕ × ℚ) (hv : v ∈ weights H) : 0 < v.1 := by
  rcases List.mem_cons.mp hv with rfl|hm
  · exact Nat.zero_lt_one
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact Nat.succ_pos _

def signal (H k : ℕ) : ℚ := (1-(base H).value k) * (pair H).value k

private theorem measured (H : ℕ) : Tracks (forecast H) (signal H) := by
  have h := signed_tail (a := H+3) (b := H+4) (by omega) (by omega) (weights H) (positive_labels H)
  have p (k : ℕ) : turn (H+3) (H+4) k = (pair H).value k := by
    rw [pair,ResidueRow.invisiblePair_value]
    rfl
  change Tracks (price (H+3) (H+4) (weights H)) (fun k ↦ (1-(base H).value k)*(pair H).value k)
  simpa only [error_exact,p] using h

def signedCell (H i : ℕ) : ℝ := (signal H (i+1) : ℝ) * width (i+1)
def wholeCross (H : ℕ) : ℝ := ∑' i : ℕ, signedCell H i

private theorem summable_signed (H : ℕ) : Summable (signedCell H) := by
  obtain ⟨e,h,_⟩ := measured H 1 (by decide)
  change Summable (fun i : ℕ ↦ (signal H (i+1) : ℝ)*width (i+1))
  simpa only [Nat.add_comm 1] using h.summable

/-- The actual finite cross term plus a signed tail gives a two-sided enclosure
of the cross term for the entire infinite row. The dividing line T is arbitrary. -/
theorem after_head (H T : ℕ) :
    |wholeCross H - (cross H T : ℝ) - ((forecast H).mean : ℝ)/((T : ℝ)+1)| ≤
      ((forecast H).spread : ℝ)/(((T : ℝ)+1)*(T+2)) := by
  obtain ⟨e,h,bound⟩ := measured H (T+1) (Nat.succ_pos T)
  have tail : HasSum (fun i : ℕ ↦ signedCell H (i+T)) e := by
    simpa only [signedCell,show ∀ i, i+T+1 = (T+1)+i from fun i ↦ by omega] using h
  have prefixEq : ∑ i ∈ range T, signedCell H i = (cross H T : ℝ) := by
    unfold signedCell cross signal width
    push_cast
    apply sum_congr rfl
    intro i _
    rw [show (i : ℝ)+1+1 = i+2 by ring]
    ring
  have split := (summable_signed H).sum_add_tsum_nat_add T
  rw [prefixEq,tail.tsum_eq] at split
  change (cross H T : ℝ)+e = wholeCross H at split
  rw [show wholeCross H - (cross H T : ℝ) = e by linarith only [split]]
  simpa only [Nat.cast_add_one,show (T : ℝ)+1+1 = T+2 by ring] using bound

/-- The two full energies differ with the sign of the full cross term. -/
theorem whole_difference (H : ℕ) (a : ℚ) :
    (row H (-a)).energy - (row H a).energy = 4*(a : ℝ)*wholeCross H := by
  have charges := (row H (-a)).hasSum_cellCharges.sub (row H a).hasSum_cellCharges
  have scaled := (summable_signed H).hasSum.mul_left (4*(a : ℝ))
  apply charges.unique (scaled.congr_fun ?_)
  intro i
  unfold signedCell width signal cellCharge
  rw [reading,reading]
  push_cast
  rw [show (i : ℝ)+1+1 = i+2 by ring]
  ring

end CleanPeaches.SignedWorksheet
