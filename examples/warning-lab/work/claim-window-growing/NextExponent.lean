import AnyModulus
import TwoRowsSameView

namespace Window.Growing
open Window.K Window.Warning Window.Meters

set_option exponentiation.threshold 5400
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def nextRow : ℕ := 469474466890083391137190365819361898328947884708331536

theorem old_loss :
    ways row24 24%29=5 ∧ 2^4199%29=15 ∧ row24%29=22 := by
  rw [show ways row24 24=(along row24 24).2 by rw [along_exact]]
  decide +kernel

theorem impossible_length (n : ℕ) :
    ways n 24 % 29 ≠ 2^4199 % 29 := by
  intro h
  have bad := (attainable29 4199).mp ⟨n,h⟩
  exact (by decide : ¬4199%28≤24) bad

theorem new_bits :
    (ways nextRow 24).log2=4200 ∧
    ways nextRow 24/2^(4200-73)=2^73 ∧
    ways nextRow 24/2^(4200-74)=2^74+1 ∧
    ways nextRow 24%2^43=0 ∧ ways nextRow 24%2^44=2^43 ∧
    ways nextRow 24%(2^17-1)=2 ∧ ways nextRow 24%(2^19-1)=2 ∧
    ways nextRow 24%(2^13-1)=2 ∧ ways nextRow 24%29=1 ∧
    ways nextRow 24>2^4200 := by
  rw [show ways nextRow 24=(along nextRow 24).2 by rw [along_exact]]
  decide +kernel

theorem new_match : Echo 24 (2^43*four) 73 nextRow 4200 := by
  obtain ⟨a,b,_,_,_,_,_,_,_,h⟩ := new_bits
  refine ⟨by decide,by decide,h,a,b,?_,?_⟩
  · rw [show ways nextRow 24=(along nextRow 24).2 by rw [along_exact]]
    unfold Nat.ModEq
    decide +kernel
  · intro hit
    obtain ⟨_,i,e⟩ := (power_iff _ _).mp hit
    rw [e,Nat.log2_two_pow] at a
    exact h.ne (by rw [e,a])

theorem crosses :
    Covers 24 three 4199 115 ∧ ¬Covers 24 four 4199 0 ∧ Covers 24 four 4200 111 :=
  ⟨at_three (by decide),mt (at_four (by decide)).mp (by decide),
    (at_four (by decide)).mpr (by decide)⟩

theorem named_prices :
    beginAt 24 1=40 ∧ jump 24=1 ∧ Cost 24 1=12 ∧ baseBits 24=0 :=
  by decide +kernel

theorem either_misses (b : ℕ) (high : 960≤b) (m : ℕ) :
    ¬Covers 24 m b (b/24+12) ∨
    ¬Covers 24 m (b+24) ((b+24)/24+12) := by
  obtain ⟨a,w,c,d⟩ := named_prices
  rw [←c]
  exact edge (by decide) m (by omega) (by omega) (by omega) (by omega)

-- The modulus alone rejects every exponent in those three residue
-- classes even when only the target's leading index is visible.
theorem all_classes (b : ℕ) (high : 1536≤b) :
    Covers 24 four b (b/24-64) ↔ b%28≤24 :=
  at_four (by omega)

theorem all_three (b : ℕ) (high : 1416≤b) :
    Covers 24 three b (b/24-59) :=
  at_three (by omega)

theorem period_examples :
    ¬Always 24 four 1 1 24 ∧ Always 24 four 4 1 24 ∧
    Always 24 four 7 1 24 ∧ ¬Always 24 four 7 1 23 := by
  simp only [exact_four_rate (by decide : 0<1) (by decide : 0<24),
    exact_four_rate (by decide : 0<4) (by decide : 0<24),
    exact_four_rate (by decide : 0<7) (by decide : 0<24),
    exact_four_rate (by decide : 0<7) (by decide : 0<23)]
  decide

end Window.Growing
