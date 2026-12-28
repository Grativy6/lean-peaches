import HighWord
import LastEighteen

namespace ExtraRun
open Window.Turn
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

/-- The output bit at i records disagreement for starting offset i.
    Digits that extend past the end impose no condition. -/
def miss (x r j : ℕ) :=
  let m := 2^count-1
  (((if r.testBit j then x ^^^ m else x) &&& m) >>> j)

def failures (x r : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => failures x r d ||| miss x r d

def Agrees (x r d i : ℕ) :=
  ∀ j<d, i+j<count → x.testBit (i+j) = r.testBit j

theorem one (x r i j : ℕ) :
    (miss x r j).testBit i=false ↔
      (i+j<count → x.testBit (i+j)=r.testBit j) := by
  unfold miss
  rw [Nat.testBit_shiftRight,Nat.add_comm j i,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases hi : i+j<count
  · cases r.testBit j <;> simp [hi,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  · simp [hi]

theorem reading (x r d i : ℕ) :
    (failures x r d).testBit i=false ↔ Agrees x r d i := by
  induction d with
  | zero => simp [failures,Agrees]
  | succ d ih =>
    rw [failures,Nat.testBit_or,Bool.or_eq_false_iff,one,ih]
    constructor
    · rintro ⟨first,last⟩ j lt
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with low|rfl
      · exact first j low
      · exact last
    · exact fun h => ⟨fun j lt => h j (by omega),h d (by omega)⟩

def Cleared (d stop : ℕ) := ∀ (j : ℕ), j<2 → ∀ (r : Fin 16) (i : ℕ), i<stop →
  ¬Agrees (word r) (tail j) d i

def certificate (j : ℕ) (r : Fin 16) :=
  failures (word r) (tail j) 18 % 2^8278 = 2^8278-1

instance (j : ℕ) (r : Fin 16) : Decidable (certificate j r) := by
  unfold certificate
  infer_instance

theorem check_even : ∀ r, certificate 0 r := by decide +kernel
theorem check_odd : ∀ r, certificate 1 r := by decide +kernel

theorem cleared : Cleared 18 8278 := by
  intro j small r i hi agree
  have ok : certificate j r := by
    interval_cases j
    · exact check_even r
    · exact check_odd r
  have no := (reading _ _ _ _).mpr agree
  unfold certificate at ok
  have good := congrArg (fun z => Nat.testBit z i) ok
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true hi,no,Bool.true_and] at good
  contradiction

theorem seventeen : Agrees (word 11) (tail 1) 17 3888 :=
  (reading _ _ _ _).mp (by decide +kernel)

theorem seven : Agrees (word 14) (tail 0) 7 8278 :=
  (reading _ _ _ _).mp (by decide +kernel)

theorem first (d : ℕ) : Agrees (word 14) (tail 0) d 8278 := by
  intro j _ lt
  exact seven j (by unfold count at lt;omega) lt

theorem price (d : ℕ) : Cleared d 8278 ↔ 18≤d := by
  constructor
  · intro good
    by_contra! cheap
    exact good 1 (by decide) 11 3888 (by decide) (fun j lt => seventeen j (by omega))
  · intro enough j tiny r i low h
    exact cleared j tiny r i low (fun t ht => h t (by omega))

theorem range (stop : ℕ) : Cleared 18 stop ↔ stop≤8278 := by
  constructor
  · intro good
    by_contra! beyond
    exact good 0 (by decide) 14 8278 beyond (first _)
  · exact fun small j tiny r i hi => cleared j tiny r i (hi.trans_le small)

end ExtraRun
