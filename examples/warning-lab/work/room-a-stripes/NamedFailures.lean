import ContinuationControls

noncomputable section
namespace Stripes.Continue
open Frequency Density Run Reflection Finset
open Window.Settling (cleared)

variable {a n p d k l u v : ℕ}

/-- The first new address cannot yet be a seed. Only a transfer
    from the parent can produce a loss on this particular split. -/
theorem absent (g : Shape a n p) (low : a < 2^d) (old : 5 ≤ d)
    (none : ¬Transfer k a n p d) : costAt k a d=0 := by
  have lo : a+2^d < 2^(d+1) := by rw [pow_succ];omega
  have max := g.cap low k
  have balance := Flow.balance k low
  have nz : symbol k (a+2^d) (d+1) ≠ 3 := fun h => none (continued g low h)
  have cap : symbol k (a+2^d) (d+1) ≤ 2 := by omega
  have impossible : ¬Seed k (a+2^d) (d+1) := by
    intro hit
    have h := weak_low (by rw [pow_succ];omega : a+2^d < 2^(d+1+1))
      ((symbol_zero (by rw [pow_succ];omega)).mp hit.2.2)
    have late := two_more old
    rw [show d+1+1=d+2 by rfl] at h
    omega
  exact (last_two le_rfl lo (by omega) cap impossible).2.2

def Law (x a d u v : ℕ) :=
  Routes x a d u v ∧ ∀ k l, k%2^d=x%2^d → ChildPair a d k l →
    (costAt k a d≠costAt l a d ↔ highBits k d%2=v%2)

theorem law59 : Law 59 10 7 0 3 :=
  from_controls (ten.mpr (by decide : 59%128=59 ∨ 59%128=78))
    (by decide) controls_ten.1 (by decide) controls_ten.2.1

theorem law78 : Law 78 10 7 0 3 :=
  from_controls (ten.mpr (by decide : 78%128=59 ∨ 78%128=78))
    (by decide) controls_ten.2.2.1 (by decide) controls_ten.2.2.2

theorem law2036 : Law 2036 18 12 2 3 :=
  from_controls (eighteen.mpr (by decide : 2036%4096=2036 ∨ 2036%4096=2077))
    (by decide) controls_eighteen.1 (by decide) controls_eighteen.2.1

theorem law2077 : Law 2077 18 12 2 3 :=
  from_controls (eighteen.mpr (by decide : 2077%4096=2036 ∨ 2077%4096=2077))
    (by decide) controls_eighteen.2.2.1 (by decide) controls_eighteen.2.2.2

theorem transfer_cost (t : Transfer k a n p d) {x : ℕ} (rule : Routes x a d u v)
    (rem : k%2^d=x%2^d) :
    costAt k a d=if highBits k d ∈ paid u v then 2 else 0 :=
  rule.cost (t.move rem) rem

theorem at138 (k : ℕ) :
    loss (cleared k) 138 8 =
      if k%512=187 ∨ k%512=206 ∨ k%512=315 ∨ k%512=334 then 2 else 0 := by
  change costAt k 10 7=_
  by_cases hit : Transfer k 10 4 3 7
  · have low : costAt k 10 7=if highBits k 7 ∈ paid 0 3 then 2 else 0 := by
      rcases ten.mp hit with one|two
      · exact transfer_cost hit law59.1 one
      · exact transfer_cost hit law78.1 two
    have eq : paid 0 3={1,2} := by decide +kernel
    have bits := ten.mp hit
    have rem := Nat.mod_mul_right_div_self k 128 4
    rw [low,eq]
    simp only [mem_insert,mem_singleton,highBits]
    split_ifs <;> omega
  · have no := mt ten.mpr hit
    rw [absent (show Shape 10 4 3 from ⟨by decide,by decide,by decide⟩) (by decide) (by decide) hit,
      ite_eq_right (by omega)]

theorem at4114 (k : ℕ) :
    loss (cleared k) 4114 13 =
      if k%16384=2036 ∨ k%16384=2077 ∨ k%16384=6132 ∨ k%16384=6173 then 2 else 0 := by
  change costAt k 18 12=_
  by_cases hit : Transfer k 18 5 4 12
  · have low : costAt k 18 12=if highBits k 12 ∈ paid 2 3 then 2 else 0 := by
      rcases eighteen.mp hit with one|two
      · exact transfer_cost hit law2036.1 one
      · exact transfer_cost hit law2077.1 two
    have eq : paid 2 3={0,1} := by decide +kernel
    have bits := eighteen.mp hit
    have rem := Nat.mod_mul_right_div_self k 4096 4
    rw [low,eq]
    simp only [mem_insert,mem_singleton,highBits]
    split_ifs <;> omega
  · have no := mt eighteen.mpr hit
    rw [absent (show Shape 18 5 4 from ⟨by decide,by decide,by decide⟩) (by decide) (by decide) hit,
      ite_eq_right (by omega)]

theorem break138 (sum : (k+l)%512=137) :
    loss (cleared k) 138 8≠loss (cleared l) 138 8 ↔
      k%256=187 ∨ k%256=206 := by
  rw [at138,at138]
  split_ifs <;> omega

theorem break4114 (sum : (k+l)%16384=4113) :
    loss (cleared k) 4114 13≠loss (cleared l) 4114 13 ↔
      k%8192=6132 ∨ k%8192=6173 := by
  rw [at4114,at4114]
  split_ifs <;> omega

end Stripes.Continue
