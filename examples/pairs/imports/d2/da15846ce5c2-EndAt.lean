import BandLoss

/- Keep the original control. Only the end of the last interval and
   the two positions for that last interval change. -/
noncomputable section
namespace Ends
open Stripes.Binary Stripes.Expansion Finset

def precision : ℕ := 8388612
def endAt : ℕ := 12582825
def revised : List (ℕ × ℕ) := route.take 31 ++ [(endAt,8388609)]
def middle : ℕ := 12582816
def originalDepth : List (ℕ × ℕ) := route.take 31 ++ [(middle,8388603)]

theorem exact_depth : correctAt control precision ∧ ¬ correctAt control (precision+1) := by
  unfold correctAt
  decide +kernel

theorem new_marks : plan control precision endAt 64 revised = true := by decide +kernel
theorem old_marks : plan control precisionBits middle 64 originalDepth = true := by decide +kernel

theorem price : (slots revised).card=64 := by
  have cap := slot_count revised
  rw [show 2*revised.length=64 by decide] at cap
  have low := minimum_bits (x:=control) (D:=slots revised)
    (fun _ lo hi => plan_sound new_marks lo (hi.trans (by decide : lastWidth ≤ endAt)))
  exact Nat.le_antisymm cap low

theorem good {m y : ℕ} (late : 28 ≤ m) (cap : m ≤ endAt)
    (yes : Mirror m y) : Full m (right 1 3 m y) :=
  certified_route exact_depth.1 (by decide) new_marks late cap yes

theorem both {m : ℕ} (late : 28 ≤ m) (cap : m ≤ endAt) :
    ∃ y z, Mirror m y ∧ Mirror m z ∧ y+z=3*2^(m-6) ∧ y ≠ z ∧
      Full m (right 1 3 m y) ∧ Full m (right 1 3 m z) := by
  obtain ⟨y,z,a,b,total,diff⟩ := pair_exists late
  exact ⟨y,z,a,b,total,diff,good late cap a,good late cap b⟩

def admits (x d m : ℕ) := ∃ D : Finset ℕ, (∀ i ∈ D, i+2 ≤ d) ∧ mixed x m D

theorem ceiling {x d m : ℕ} (enough : admits x d m) : bandLo m+3 ≤ d := by
  obtain ⟨D,hi,read⟩ := enough
  obtain ⟨j,jd,low,_,zero⟩ := read false
  obtain ⟨k,kd,second,_,one⟩ := read true
  have a := hi j jd
  have b := hi k kd
  have diff : j ≠ k := by rintro rfl;rw [zero] at one;contradiction
  omega

theorem last_possible {m : ℕ} (late : 64 ≤ m) :
    (∃ d, correctAt control d ∧ admits control d m) ↔ m ≤ endAt := by
  constructor
  · rintro ⟨d,square,enough⟩
    have len : d ≤ precision := by
      by_contra! too
      apply exact_depth.2
      exact Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow 2 too)
        (Nat.dvd_iff_mod_eq_zero.mpr square))
    have lo := ceiling enough
    by_contra! beyond
    have up := left_grows (show endAt+1 ≤ m by omega)
    have value : bandLo (endAt+1)+3>precision := by decide
    omega
  · intro short
    exact ⟨precision,exact_depth.1,slots revised,fun _ hj => plan_depth new_marks hj,
      plan_sound new_marks late short⟩

theorem former {m : ℕ} (late : 64 ≤ m) :
    admits control precisionBits m ↔ m ≤ middle := by
  constructor
  · rintro ⟨D,size,read⟩
    by_contra! large
    have lo := left_grows (show middle+1 ≤ m by omega)
    have edge : bandLo (middle+1)=8388604 := by decide
    obtain ⟨j,mem,low,_,zero⟩ := read false
    have top := size j mem
    unfold precisionBits at top
    have ends : j=8388604 ∨ j=8388605 ∨ j=8388606 := by omega
    have fixed : control.testBit 8388604=true ∧ control.testBit 8388605=true ∧
        control.testBit 8388606=true := by decide +kernel
    rcases ends with rfl|rfl|rfl
    · exact Bool.false_ne_true (zero.symm.trans fixed.1)
    · exact Bool.false_ne_true (zero.symm.trans fixed.2.1)
    · exact Bool.false_ne_true (zero.symm.trans fixed.2.2)
  · intro short
    exact ⟨slots originalDepth,fun _ hj => plan_depth old_marks hj,plan_sound old_marks late short⟩

end Ends
