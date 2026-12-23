import Turning
import TurnTables
noncomputable section
namespace Window.Three
open Window.K Window.Warning Window.Exponents Window.Prefix Finset

open Window.Hundred
set_option exponentiation.threshold 32768
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
variable {k Q m N d j i q a b t r L x y : ℕ}
variable {S : Finset ℕ}

def twin := 16+17*initialPeriod
def phase (b : ℕ) := b/nextPeriod%3
def travel (a i : ℕ) := a+nextPeriod*i

theorem constants :
    Nat.lcmUpto 70=initialPeriod ∧ Nat.lcmUpto 71=nextPeriod ∧
    nextPeriod=initialPeriod*71 ∧ extra=16+initialPeriod*18 ∧
    32<twin ∧ twin<extra ∧ extra<nextPeriod := by decide +kernel

theorem old_free : extra<nextPeriod := constants.2.2.2.2.2.2
theorem twin_free : twin<nextPeriod := constants.2.2.2.2.2.1.trans old_free

theorem lift_phase (h : b%nextPeriod=a) :
    b%(nextPeriod*3)=travel a (phase b) := by
  have small := Nat.mod_lt b (by decide : 0<nextPeriod)
  have j := Nat.mod_lt (b/nextPeriod) (by decide : 0<3)
  have less : travel a (phase b)<nextPeriod*3 := by
    unfold travel phase nextPeriod at *; omega
  have m := ((Nat.mod_modEq (b/nextPeriod) 3).mul_left' nextPeriod).add_left a
  have eq := Nat.mod_add_div b nextPeriod
  rw [h] at eq
  rw [eq] at m
  exact (show b%(nextPeriod*3) = travel a (phase b)%(nextPeriod*3) from m.symm).trans
    (Nat.mod_eq_of_lt less)

theorem raw_iff (ha : a<nextPeriod) (top : i<3) :
    b%(nextPeriod*3)=travel a i ↔ b%nextPeriod=a ∧ phase b=i := by
  constructor
  · intro e
    have low : b%nextPeriod=a := by
      rw [←Nat.mod_mul_right_mod b nextPeriod 3,e,travel,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha]
    have eq := (lift_phase low).symm.trans e
    unfold travel nextPeriod at eq
    exact ⟨low,by omega⟩
  rintro ⟨low,rfl⟩
  exact lift_phase low

theorem phase_bound (b : ℕ) : phase b<3 := Nat.mod_lt _ (by decide)

def value (g : Panel) (a i : ℕ) := 2^(travel a i % g.d)%g.q

theorem table_value {v : Panel} (ok : Sound 16 v)
    (dv : v.d∣nextPeriod*3) (eq : b%nextPeriod=a) :
    2^b%v.q=value v a (phase b) := by
  have e := shift ok.loop b
  rw [←Nat.mod_mod_of_dvd b dv,lift_phase eq] at e
  exact e

theorem must_appear {v : Panel} (ok : Sound 16 v) (dv : v.d∣nextPeriod*3)
    (eq : b%nextPeriod=a) (passes : ways n 16 ≡ 2^b [MOD v.q]) :
    see v (travel a (phase b)) = true := by
  have acc := (Window.Inside.row_digit ok.prime (Nat.mod_modEq n v.q) ok.high).trans passes
  have e : ways (n%v.q) 16%v.q=value v a (phase b) :=
    (show ways (n%v.q) 16%v.q=2^b%v.q from acc).trans (table_value ok dv eq)
  have seen := ok.direct _ (Nat.mod_lt n ok.prime.pos)
  rw [e] at seen
  exact seen

theorem split_period :
    turns nextPeriod 5751=3 ∧ ¬5751∣nextPeriod ∧ 5751∣nextPeriod*3 ∧
    turns nextPeriod 162=3 ∧ turns nextPeriod 1620=3 := by decide +kernel

theorem three_values :
    (List.range 3).map (value card11503 extra)=[10441,2387,10178] ∧
    ∀ i∈List.range 3, see card11503 (travel extra i)=false := by decide +kernel

theorem precisely_three :
    reading nextPeriod 11503 extra y ↔ y=10441 ∨ y=2387 ∨ y=10178 := by
  have cycle : 2^5751 ≡ 1 [MOD 11503] := safe11503.loop
  rw [exact_readings old_free (by decide : 0<5751) cycle,split_period.1]
  have entry (i : ℕ) : 2^(extra+nextPeriod*i)%11503 = value card11503 extra i :=
    shift cycle _
  have mem : y∈(List.range 3).map (value card11503 extra) ↔
      ∃ i<3, 2^(extra+nextPeriod*i)%11503=y := by
    simp only [List.mem_map,List.mem_range,entry]
  rw [←mem,three_values.1]
  simp

theorem no_continuation (label : b%nextPeriod=extra) (n : ℕ) :
    ¬ ways n 16 ≡ 2^b [MOD 11503] := by
  intro good
  have seen := must_appear safe11503 (by decide) label good
  rw [three_values.2 _ (List.mem_range.mpr (phase_bound _))] at seen
  contradiction

end Window.Three
