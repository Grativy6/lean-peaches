import RunNames

namespace WidthGuard

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def allMap (f : (Nat → Nat) → Prop) := ∀ p, f p
def plusN (a b : Nat) := a+b
def nextN (a : Nat) := a+1
def zero := 0
def one := 1
def slots (b : Nat) := RunNames.power b
def clip (k n : Nat) := slots (min k n)

def Doubles : (Nat → Nat) → Prop :=
fun f => both (eqN (f zero) one)
  (allN (fun n => eqN (f (nextN n)) (plusN (f n) (f n))))

def AnchorLaw : Prop :=
Doubles slots

def PositiveLaw : Prop :=
allN (fun n => ltN zero (slots n))

def UniqueLaw : Prop :=
allMap (fun f => iffP (Doubles f) (allN (fun n => eqN (f n) (slots n))))

def PrefixLaw : Prop :=
allN (fun k => allMap (fun f =>
  iffP (both (eqN (f zero) one)
          (allN (fun n => implies (ltN n k)
            (eqN (f (nextN n)) (plusN (f n) (f n))))))
       (allN (fun i => implies (leN i k) (eqN (f i) (slots i))))))

def EscapeLaw : Prop :=
allN (fun k => both
  (allN (fun i => implies (leN i k) (eqN (clip k i) (slots i))))
  (ltN (clip k (nextN k)) (slots (nextN k))))

def SixLaw : Prop :=
both (eqN (slots 6) 64) (eqN (clip 5 6) 32)

theorem anchor_law : AnchorLaw := by
  exact RunNames.radix_law

theorem positive_law : PositiveLaw := by
  intro n
  change 0 < 2^n
  exact Nat.pow_pos (by decide)

theorem unique_law : UniqueLaw := by
  intro f
  constructor
  · rintro ⟨base,step⟩ n
    induction n with
    | zero => exact base
    | succ n ih =>
      change f n = slots n at ih
      change f (n+1) = slots (n+1)
      have recF : f (n+1) = f n+f n := step n
      rw [recF,ih]
      exact (anchor_law.2 n).symm
  intro pointwise
  have e : ∀ n, f n = slots n := pointwise
  rw [funext e]
  exact anchor_law

theorem prefix_law : PrefixLaw := by
  intro k f
  constructor
  · rintro ⟨base,step⟩ i h
    induction i with
    | zero => exact base
    | succ i ih =>
      have small : i < k := h
      have last : f i = slots i := ih (Nat.le_of_lt small)
      have recF : f (i+1) = f i + f i := step i small
      change f (i+1) = slots (i+1)
      rw [recF,last]
      exact (anchor_law.2 i).symm
  intro pointwise
  refine ⟨pointwise 0 (Nat.zero_le _),fun i h => ?_⟩
  have before : f i = slots i := pointwise i (Nat.le_of_lt h)
  have after : f (i+1) = slots (i+1) := pointwise _ h
  change f (i+1) = f i + f i
  rw [before,after]
  exact anchor_law.2 i

theorem escape_law : EscapeLaw := by
  intro k
  constructor
  · intro i h
    exact congrArg slots (Nat.min_eq_right h)
  change slots (min k (k+1)) < slots (k+1)
  rw [Nat.min_eq_left (Nat.le_succ k)]
  have double : slots (k+1) = slots k+slots k := anchor_law.2 k
  rw [double]
  exact Nat.lt_add_of_pos_right (positive_law k)

theorem six_law : SixLaw := by
  exact ⟨RunNames.six_law,rfl⟩

end WidthGuard
