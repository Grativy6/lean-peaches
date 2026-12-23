import InTheDigits
namespace Window.EvenRoot
open Window.Turn

-- s is the initial number of fractional bits beyond the fixed margin.
-- No convergence result is assumed. Check both square inequalities.
def refineRoot (a s : ℕ) : ℕ → ℕ
  | 0 => Nat.sqrt (a <<< (2*s))
  | l+1 =>
    let u := refineRoot a s l <<< (s*2^l)
    (u+(a <<< (s*2^(l+2)))/u)/2

def start (m j : ℕ) := seedBase m * 2^j * 2^128
def digits (m l : ℕ) := m*2^l+64
def readWord (m j l : ℕ) := refineRoot (start m j) m l
def exactWord (m j l : ℕ) :=
  let y := readWord m j l
  let z := start m j <<< (m*2^(l+1))
  decide (y*y≤z ∧ z<(y+1)*(y+1) ∧ ones y 6=0)

theorem exact_test (m j l : ℕ) :
    exactWord m j l=true ↔ readWord m j l=word m j (digits m l) ∧
      ones (word m j (digits m l)) 6=0 := by
  have square : start m j <<< (m*2^(l+1))=target m j (digits m l) := by
    rw [start,Nat.shiftLeft_eq,target,mul_assoc,←pow_add,←pow_mul]
    rw [show 128+m*2^(l+1)=digits m l*2 by unfold digits;rw [pow_succ,←mul_assoc];omega]
  simp only [exactWord,square,decide_eq_true_eq,←Nat.le_sqrt,←Nat.sqrt_lt,word]
  constructor
  · rintro ⟨a,b,c⟩
    have h := le_antisymm a (Nat.le_of_lt_succ b)
    exact ⟨h,h ▸ c⟩
  · rintro ⟨h,c⟩
    rw [h]
    exact ⟨le_rfl,Nat.lt_succ_self _,c⟩

end Window.EvenRoot
