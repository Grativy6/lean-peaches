import FirstSix

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds Stripes.Continue Deep Window.Settling

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

def earlyTest (k q : ℕ) : Prop :=
  match q with
  | 8 => k%512=187 ∨ k%512=206 ∨ k%512=315 ∨ k%512=334
  | 9 => k%2048=1102 ∨ k%2048=1614 ∨ k%1024=571
  | 10 => k%8192=78 ∨ k%8192=6222
  | 11 => k%32768=10318 ∨ k%32768=18510
  | 12 => k%131072=26702 ∨ k%131072=59470
  | 13 => k%262144=125006
  | _ => False
open scoped Classical

theorem right_observations :
    symbol 590 650 10=3 ∧ symbol 4174 1162 11=3 ∧
    symbol 2126 2186 12=3 ∧ symbol 92238 4234 13=3 :=
  ⟨third (c:=19) (h:=31) (by decide) (by decide) (by decide) (by decide +kernel) (by decide),
   third (c:=22) (h:=36) (by decide) (by decide) (by decide) (by decide +kernel) (by decide),
   third (c:=25) (h:=39) (by decide) (by decide) (by decide) (by decide +kernel) (by decide),
   third (c:=28) (h:=46) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)⟩

theorem earlier (k : ℕ) (lo : 8 ≤ q) (hi : q ≤ 13) :
    loss (cleared k) 138 q=if earlyTest k q then 2 else 0 := by
  by_cases first : q=8
  · subst q
    simp only [earlyTest,at138]
  have odd := final_step (k:=k) odd_stop.1 (by decide) odd_stop.2
  by_cases even : k%2=0
  · have six := even_stop.1
    have five := (left_alive six (by decide) (early_budget (by decide))).1
    have four := (left_alive five (by decide) (early_budget (by decide))).1
    have three := (left_alive four (by decide) (early_budget (by decide))).1
    have parity : 518222%2=k%2 := by omega
    obtain ⟨a,b,c,d⟩ := right_observations
    have q9 := moving (m:=2) three (by decide) (by decide)
      (by decide : 590%2^(widthAt 7 2)=518222%2^(widthAt 7 2)) a parity
    have q10 := moving (m:=3) four (by decide) (by decide)
      (by decide : 4174%2^(widthAt 7 3)=518222%2^(widthAt 7 3)) b parity
    have q11 := moving (m:=4) five (by decide) (by decide)
      (by decide : 2126%2^(widthAt 7 4)=518222%2^(widthAt 7 4)) c parity
    have q12 := moving (m:=5) six (by decide) (by decide)
      (by decide : 92238%2^(widthAt 7 5)=518222%2^(widthAt 7 5)) d parity
    have q13 := final_step six (by decide) even_stop.2 parity
    have : 9 ≤ q := by omega
    interval_cases q
    · rw [q9];apply if_congr _ rfl rfl;norm_num [highBits,widthAt,earlyTest];omega
    · rw [q10];apply if_congr _ rfl rfl;norm_num [highBits,widthAt,earlyTest];omega
    · rw [q11];apply if_congr _ rfl rfl;norm_num [highBits,widthAt,earlyTest];omega
    · rw [q12];apply if_congr _ rfl rfl;norm_num [highBits,widthAt,earlyTest];omega
    · rw [q13];apply if_congr _ rfl rfl;norm_num [highBits,widthAt,earlyTest];omega
  have parity : 59%2=k%2 := by omega
  by_cases second : q=9
  · subst q
    rw [odd parity]
    apply if_congr _ rfl rfl
    norm_num [highBits,widthAt,earlyTest]
    omega
  have cap := capped odd_stop.1 (by decide) odd_stop.2 parity (by omega : 7+(2+1) ≤ q)
  have loD : 138 < 2^q := (by decide : 138 < 2^8).trans_le
    (Nat.pow_le_pow_right (by decide) lo)
  have no := mt (seeds138 k q).mp (by omega)
  rw [(last_two le_rfl loD (by omega) cap no).2.2]
  have : 10 ≤ q := by omega
  interval_cases q <;> simp only [earlyTest] <;> split <;> omega

/-- Every normalized split at the ordinary address 138.
    No upper bound on q, k or the other branches of the tree. -/
theorem every_depth (k : ℕ) (lo : 138 < 2^q) :
    loss (cleared k) 138 q =
      if (if q < 14 then earlyTest k q else lateTest k q) then 2 else 0 := by
  by_cases low : q < 14
  · have old : 8 ≤ q := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : q ≤ 7)
      omega
    simp only [ite_eq_left low]
    exact earlier k old (by omega)
  simp only [ite_eq_right low]
  exact late_loss k (by omega)

end Stripes.Reentry
