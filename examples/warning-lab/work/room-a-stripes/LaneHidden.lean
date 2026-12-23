import LaneDecisions
import LanePaths
import LaneBlock

noncomputable section
namespace Stripes.Lanes
open Finset Slide Duo Window.Roots

def beginning (j : ℕ) := atBit j-17

theorem offset (j : ℕ) : beginning j+17=atBit j := by
  rw [beginning,Nat.sub_add_cancel]
  exact le_trans (by decide : 17≤principal) (Nat.le_add_right _ _)

theorem reference : twin=862346668373792835760175 := by decide

theorem twin_full : fullBlock twin := twin_block

theorem same_word (j : ℕ) : beginning j%2^83=twin := by
  have link : beginning j=principal-17+j*2^136 := by
    unfold beginning atBit principal
    omega
  rw [link,Nat.add_mod,Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by decide : 83 ≤ 136)) _),add_zero,Nat.mod_mod]
  decide

theorem same_answers {s : ℕ} (rem : s%2^83=twin) :
    both s 38 ∧ s%2^83 ∈ retained := by
  apply survives
  rw [← Nat.mod_mod_of_dvd s (show 32768 ∣ 2^83 from pow_dvd_pow 2 (by decide : 15≤83)),
    rem];decide

theorem reference_answers : both twin 38 ∧ twin%2^83 ∈ retained :=
  same_answers (Nat.mod_eq_of_lt (by decide))

theorem rejected {s : ℕ} (entry : s%2^136=beginning 0)
    (stop : s%2^139≠beginning 5) :
    s%2^83=twin ∧ both s 38 ∧ s%2^83 ∈ retained ∧
      (places (s+17)).card+2 ≤ s+17 ∧ ¬fullBlock s := by
  have rem : s%2^83=twin := by
    rw [← Nat.mod_mod_of_dvd s (pow_dvd_pow 2 (by decide : 83≤136)),entry]
    exact same_word 0
  have small : (s+17)%2^136=principal := by
    rw [Nat.add_mod,entry]
    decide
  have high : (s+17)%2^139≠atBit 5 := by
    intro eq
    have taken : s+17 ≡ beginning 5+17 [MOD 2^139] := by
      rw [Nat.ModEq,eq];decide
    have same := Nat.ModEq.add_right_cancel' 17 taken
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by decide : beginning 5<2^139)] at same
    exact stop same
  obtain ⟨path,pass⟩ := same_answers rem
  have paid := lose small high
  refine ⟨rem,path,pass,paid,?_⟩
  intro full
  rw [full 17 (by decide)] at paid
  omega

theorem counterexample :
    fullBlock twin ∧ ¬fullBlock (beginning 0) ∧
    beginning 0%2^83=twin%2^83 ∧
    both (beginning 0) 38 ∧ beginning 0%2^83 ∈ retained ∧
    (places (twin+17)).card=twin+17 ∧
    (places (beginning 0+17)).card+2=beginning 0+17 := by
  obtain ⟨rem,path,keep,_,bad⟩ := rejected (s:=beginning 0) (by decide) (by decide)
  exact ⟨twin_full,bad,by rw [rem,Nat.mod_eq_of_lt (by decide : twin<2^83)],
    path,keep,twin_full 17 (by decide),by rw [offset];exact exact_zero⟩

/-- Starts in the one skipped subclass still require a separate
    calculation, even when we know this one count. -/
theorem changed_count :
    beginning 5=beginning 1+2^138 ∧
    beginning 1%2^138=beginning 5%2^138 ∧
    (places (beginning 1+17)).card+2=beginning 1+17 ∧
    (places (beginning 5+17)).card=beginning 5+17 := by
  rw [offset,offset]
  exact ⟨by decide,by decide,exact_one,exact_five⟩

end Stripes.Lanes
