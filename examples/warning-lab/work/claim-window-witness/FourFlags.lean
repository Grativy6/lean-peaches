import CheckRuns0
import CheckRuns1
import CheckRuns2
import CheckRuns3

namespace Window.Witness
open Window.Samples Window.K Window.Warning
set_option exponentiation.threshold 1200000

theorem checked (i : ℕ) (lt : i<16) : Check i := by
  interval_cases i
  · exact proof0
  · exact proof1
  · exact proof2
  · exact proof3
  · exact proof4
  · exact proof5
  · exact proof6
  · exact proof7
  · exact proof8
  · exact proof9
  · exact proof10
  · exact proof11
  · exact proof12
  · exact proof13
  · exact proof14
  · exact proof15

theorem record21_iff (i u : ℕ) :
    (record21 i).testBit u=true ↔ (i=0 ∧ u=317810) ∨ (i=1 ∧ u=5) ∨
      (i=6 ∧ u=642368) ∨ (i=9 ∧ u=179515) := by
  unfold record21
  split_ifs <;> simp only [Nat.testBit_two_pow,decide_eq_true_eq,Nat.zero_testBit,
    Bool.false_eq_true,false_iff] <;> omega

theorem record22_iff (i u : ℕ) :
    (record22 i).testBit u=true ↔ i=1 ∧ u=5 := by
  unfold record22
  split_ifs <;> simp only [Nat.testBit_two_pow,decide_eq_true_eq,Nat.zero_testBit,
    Bool.false_eq_true,false_iff] <;> omega

-- The bounded prefix ends two bits below the available precision.
-- No row in the test can be an uncaught continuation beyond the screen.
def early (n : ℕ) := n<2^1048572

theorem through19 {n d : ℕ} (hi : early n) (dv : 2^d ∣ ways n 16) : d<1048574 := by
  by_contra! ge
  exact hi.not_ge (best_stage19.1 n (dvd_trans (Nat.pow_dvd_pow _ ge) dv))

theorem mark21 {n : ℕ} (pos : n≠0) (hi : early n) (dv : 2^(n.log2+18) ∣ ways n 16) :
    (record21 (n%16)).testBit n.log2=true ∧ prefixAt (n%16) n.log2=n := by
  have e := through19 hi dv
  have test := (run_iff (m:=4) (j:=19) (d:=n.log2+18) (L:=21) pos
    (by change n.log2+18≤1048574;omega) (by omega)).mp dv
  change (alert (root16 (n%16)) visibleBits 21).testBit n.log2=true ∧ _ at test
  rwa [(checked _ (Nat.mod_lt _ (by decide : 0<16))).1] at test

theorem mark22 {n : ℕ} (pos : n≠0) (hi : early n) (dv : 2^(n.log2+19) ∣ ways n 16) :
    (record22 (n%16)).testBit n.log2=true ∧ prefixAt (n%16) n.log2=n := by
  have e := through19 hi dv
  have test := (run_iff (m:=4) (j:=19) (d:=n.log2+19) (L:=22) pos
    (by change n.log2+19≤1048574;omega) (by omega)).mp dv
  change (alert (root16 (n%16)) visibleBits 22).testBit n.log2=true ∧ _ at test
  rwa [(checked _ (Nat.mod_lt _ (by decide : 0<16))).2] at test

theorem at33 : prefixAt 1 5=33 := by
  have d : 2^(Nat.log2 33+18) ∣ ways 33 16 := by
    rw [(odd_half 16).1]
    decide +kernel
  have e := (mark21 (by decide : 33≠0) (by unfold early;decide +kernel) d).2
  exact e

theorem top (n : ℕ) (hi : early n) : 2^(n.log2+19) ∣ ways n 16 ↔ n=33 := by
  constructor
  · intro h
    by_cases z : n=0
    · subst n
      revert h
      decide +kernel
    obtain ⟨flag,p⟩ := mark22 z hi h
    obtain ⟨i,l⟩ := (record22_iff _ _).mp flag
    rwa [i,l,at33,eq_comm] at p
  · rintro rfl
    rw [(odd_half 16).1]
    decide +kernel

end Window.Witness
