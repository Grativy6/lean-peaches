import BothLimits

/- The mask for a non-power-of-two size is two overlapping masks
   of the same power-of-two size. The endpoint is part of the test. -/
namespace EarlySignal
open Window.K Window.Warning Window.EvenRoot Window.Turn

def Run (x i h : ℕ) := ∀ t<h, x.testBit (i+t)=true
def Report (x h i e : ℕ) :=
  Run x i h ∧ (∀ j, ¬Run x j (h+1)) ∧ (x+1)%2^(e+1)=2^e
def Clears (x c d : ℕ) := ∀ i, ¬Run x i (c+d)

def block (x h j : ℕ) :=
  let z := ones x j
  z &&& (z >>> (h+1-2^j))
def check (x h i e j : ℕ) :=
  decide ((x >>> i)%2^h=2^h-1 ∧ block x h j=0 ∧ (x+1)%2^(e+1)=2^e)

theorem run (x i h : ℕ) (eq : (x >>> i)%2^h=2^h-1) : Run x i h := by
  intro t low
  have dig := congrArg (fun n => Nat.testBit n t) eq
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true low,Bool.true_and] using dig

theorem observe {x h i e j : ℕ} (small : 2^j≤h+1) (test : check x h i e j=true) :
    Report x h i e := by
  rw [check,decide_eq_true_eq] at test
  obtain ⟨pre,no,end0⟩ := test
  refine ⟨run _ _ _ pre,?_,end0⟩
  intro r full
  have ok : (block x h j).testBit r=true := by
    rw [block,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,ones_iff,ones_iff]
    constructor
    · exact fun t lt => full t (by omega)
    · intro t lt
      rw [show h+1-2^j+r+t=r+(h+1-2^j+t) by omega]
      exact full _ (by omega)
  rw [no,Nat.zero_testBit] at ok
  contradiction

theorem price {x h i e : ℕ} (ok : Report x h i e) (c d : ℕ) :
    Clears x c d ↔ h<c+d := by
  constructor
  · intro all
    by_contra! less
    exact all i (fun t ht => ok.1 t (by omega))
  · intro high r full
    exact ok.2.1 r (fun t ht => full t (by omega))

theorem stretch {x h i e l : ℕ} (ok : Report x h i e) (j : ℕ)
    (deep : 2^l ∣ x/2^j+1) : l≤h := by
  by_contra! bad
  apply ok.2.1 j
  intro t ht
  have bit := low_bits deep t (by omega)
  rwa [Nat.testBit_div_two_pow,Nat.add_comm] at bit

end EarlySignal
