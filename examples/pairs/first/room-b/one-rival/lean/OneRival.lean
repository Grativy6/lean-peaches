import OutsideLCM
open Window.Block Window.Warning

namespace OneRival

def eqN (a b : Nat) := a = b
def neN (a b : Nat) := a ≠ b
def leN (a b : Nat) := a ≤ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def oddK (k : Nat) := Odd k
def warns (n k : Nat) := Extra n k
def common (k : Nat) := Nat.lcmUpto k
def divides (a b : Nat) := a ∣ b
def power (n : Nat) := 2^n

def Later : Nat → Nat → Prop :=
fun k n => both (warns n k) (neN n (nextN (timesN 2 k)))

def Escapes : Nat → Nat → Prop :=
fun k n => both (Later k n) (negP (divides (nextN n) (common k)))

def UniqueLaw : Prop :=
allN (fun k => allN (fun n => allN (fun m => implies (leN 5 k) (implies (oddK k)
  (implies (Escapes k n) (implies (Escapes k m) (eqN n m)))))))

def TwiceLaw : Prop :=
allN (fun k => allN (fun n => implies (leN 5 k) (implies (oddK k)
  (implies (Later k n) (divides (nextN n) (timesN (common k) 2))))))

def ShapeLaw : Prop :=
allN (fun k => allN (fun n => implies (leN 5 k) (implies (oddK k)
  (implies (Escapes k n) (someN (fun d => eqN (nextN k) (power d)))))))

theorem unique_law : UniqueLaw := by
  rintro k n m low odd ⟨⟨a,u⟩,d⟩ ⟨⟨b,v⟩,e⟩
  exact Window.Block.unique_outside low odd a b u v d e

theorem twice_law : TwiceLaw := by
  rintro k n low odd ⟨a,u⟩
  exact Window.Block.even_divisor low odd a u

theorem shape_law : ShapeLaw := by
  rintro k n low odd ⟨⟨a,_⟩,d⟩
  change ∃ b : Nat, k+1=2^b
  by_contra gap
  exact d (Window.Block.ordinary n k (Nat.le_trans (by decide : 3≤5) low) odd gap a)

end OneRival
