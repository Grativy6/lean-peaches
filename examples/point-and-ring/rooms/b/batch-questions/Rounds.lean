import PriceAfter

/-! Three batches on the original 69 reports, with no reading of the
hidden split after a batch other than its reply bits. The pair of bounds
fed to a query always applies to the unedited report. -/
namespace RingLab.RoundB
open RingLab.Later

abbrev Reply := ℕ × ℕ → Bool
def sender (t d : ℕ) : Reply := fun z => decide (value 137 d z.1 z.2 ≤ t)

def fourth (ask : Reply) (base w : ℕ) : ℕ :=
  let a := ask (138-2*(base+w),base+3*w-1)
  let b := ask (138-2*(base+2*w),137)
  if b then (if a then 0 else 1) else (if a then 3 else 2)

def sixth (ask : Reply) (base : ℕ) : ℕ :=
  let a := ask (138-2*(base+1),base+3)
  let b := ask (138-2*(base+2),base+4)
  let c := ask (138-2*(base+3),137)
  if c then 2-(a.toNat+b.toNat) else 3+a.toNat+b.toNat

/-- Two bits, then two bits, then three bits. -/
def seven (ask : Reply) : ℕ :=
  let x := 18*fourth ask 0 18
  let y := x+5*fourth ask x 5
  y+sixth ask y

def past (ask : Reply) (k : ℕ) : ℕ :=
  if k ≤ 16 then (!ask (32-2*k,137)).toNat else (ask (137,k-17)).toNat

def third (ask : Reply) (base w : ℕ) : ℕ :=
  past ask (base+w)+past ask (base+2*w)

/-- Two bits in each of the three rounds. -/
def six (ask : Reply) : ℕ :=
  let a := ask (18,8)
  let b := ask (0,137)
  let x := if b then (if a then 0 else 7) else (if a then 25 else 16)
  let y := x+3*third ask x 3
  y+third ask y 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem all69 : ∀ d : Fin 69, seven (sender 136 d.val) = code 137 136 d.val := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem all32 : ∀ d : Fin 69, six (sender 30 d.val) = code 137 30 d.val := by
  decide +kernel

theorem thereafter {t : ℕ} (dec : Reply → ℕ)
    (good : ∀ d : Fin 69, dec (sender t d.val) = code 137 t d.val)
    (d : Fin 69) (u v : ℕ) :
    answer 137 t (representative 137 t (dec (sender t d.val))) u v ↔
      answer 137 t d.val u v := by
  rw [good]
  exact decode (by omega) _ _

theorem first_clock (d : Fin 69) (u v : ℕ) :
    answer 137 136 (representative 137 136 (seven (sender 136 d.val))) u v ↔
      answer 137 136 d.val u v := thereafter seven all69 d u v

theorem second_clock (d : Fin 69) (u v : ℕ) :
    answer 137 30 (representative 137 30 (six (sender 30 d.val))) u v ↔
      answer 137 30 d.val u v := thereafter six all32 d u v

/-- On 32 ordered classes a rejection interval with two internal cuts
has length at least 17. A balanced query is necessarily one central cut. -/
theorem central {l r : ℕ}
    (spacing : 0 < l → r < 32 → l+17 ≤ r)
    (half : min r 32 - min l 32 = 16) :
    (l = 0 ∧ r = 16) ∨ (l = 16 ∧ 32 ≤ r) := by omega

/-- Capacities at the staircases in the paper proof. -/
def symbols (q : ℕ) := max 1 (2*q)

theorem two69 {p q : ℕ} (capacity : 69 ≤ symbols p * symbols q) :
    9 ≤ p+q := by
  by_contra! h
  have a : p ≤ 8 := by omega
  have b : q ≤ 8 := by omega
  interval_cases p <;> norm_num [symbols] at capacity <;> omega

theorem three69 {p q r : ℕ}
    (capacity : 69 ≤ symbols p * symbols q * symbols r) : 7 ≤ p+q+r := by
  have h (k : ℕ) : symbols k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rcases k with _|k
      · decide
      unfold symbols at *
      rw [pow_succ]
      omega
  have step : 69 ≤ 2^(p+q+r) := by
    rw [pow_add,pow_add]
    exact capacity.trans (Nat.mul_le_mul (Nat.mul_le_mul (h p) (h q)) (h r))
  by_contra! bad
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show p+q+r ≤ 6 by omega)
  omega

#print axioms all69
#print axioms all32
#print axioms thereafter
#print axioms first_clock
#print axioms second_clock
#print axioms central
#print axioms two69
#print axioms three69
end RingLab.RoundB
