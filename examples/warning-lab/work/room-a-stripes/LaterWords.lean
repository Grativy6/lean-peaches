import LaterSites

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

open Lifted

def residue (i : ℕ) := (dataAt i).x%2^(dataAt i).W

def rest (i : ℕ) :=
  let z := dataAt i
  if 2*(z.D:ℤ)+orderAt i=z.C then 3 else 4

def accepted (i : ℕ) :=
  let z := dataAt i
  let S := extensions (price i) z.W (residue i)
  if 2*(z.D:ℤ)+orderAt i=z.C then S.erase z.x else S

theorem sizes (i : ℕ) : 3 ≤ rest i ∧ rest i ≤ 4 := by
  unfold rest
  dsimp only
  split <;> decide

theorem member (k i : ℕ) :
    k ∈ accepted i ↔ k < 2^price i ∧ k%2^(dataAt i).W=residue i ∧
      (2*((dataAt i).D:ℤ)+orderAt i=(dataAt i).C → k≠(dataAt i).x) := by
  simp only [accepted,extensions]
  split <;> simp only [mem_erase,mem_filter,mem_range] <;> tauto

theorem count (i : ℕ) : (accepted i).card=rest i := by
  have basic := extension_count (u:=residue i) (Nat.mod_lt _ (Nat.two_pow_pos (dataAt i).W))
    (show (dataAt i).W ≤ price i from Nat.le_add_right _ _)
  rw [show price i-(dataAt i).W=2 by unfold price;omega] at basic
  have present : (dataAt i).x ∈ extensions (price i) (dataAt i).W (residue i) :=
    mem_filter.mpr ⟨mem_range.mpr (dataAt i).row.short,rfl⟩
  simp only [accepted,rest]
  split
  · rw [card_erase_of_mem present,basic];decide
  exact basic

theorem recognizes (k i : ℕ) : earns i k ↔ k%2^price i ∈ accepted i := by
  rw [member,and_iff_right (Nat.mod_lt _ (Nat.two_pow_pos _)),
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show (dataAt i).W ≤ price i from Nat.le_add_right _ _))]
  unfold earns residue price
  simp only [sent]
  tauto

def gain (i : ℕ) : ℝ := (rest i:ℝ)/2^price i

def wordsBelow (X i : ℕ) := RunMass.before X (price i) (accepted i)

theorem members (X i k : ℕ) : k ∈ wordsBelow X i ↔ k < X ∧ earns i k := by
  rw [wordsBelow,RunMass.before,mem_filter,mem_range,recognizes]

theorem cost_error (X i : ℕ) :
    |((wordsBelow X i).card:ℝ)-X*gain i| ≤ 4 := by
  have le : ((accepted i).card:ℝ) ≤ 4 := by rw [count];exact_mod_cast (sizes i).2
  have h := RunMass.error (S:=accepted i) (e:=price i)
    (fun _ h => ((member _ _).mp h).1) X
  rw [count] at h le
  exact h.trans le

end Stripes.Share
