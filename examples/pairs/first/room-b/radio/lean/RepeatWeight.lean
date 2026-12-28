import Order
import Std

namespace RepeatWeight

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def allB (f : Bool → Prop) := ∀ i, f i
def plusN (a b : Nat) := a+b
def timesN (a b : Nat) := a*b
def zero := 0
def one := 1
def yesB := true
def noB := false
def once (b : Bool) := RadioOrder.once b
def extra (b : Bool) := RadioOrder.extra b
def loss (b : Bool) (n d : Nat) := RadioOrder.loss b n d
def contexts := RadioOrder.windows.length
def positions := (RadioOrder.windows.map Prod.fst).sum

def DataLaw : Prop :=
both (eqN contexts 86) (both (eqN positions 126)
  (both (eqN (once noB) 1111) (both (eqN (extra noB) zero)
    (both (eqN (once yesB) 981) (eqN (extra yesB) 684)))))

def LossLaw : Prop :=
allB (fun b => allN (fun n => allN (fun d =>
  eqN (loss b n d) (plusN (timesN (once b) d) (timesN (extra b) n)))))

def CrossingLaw : Prop :=
allN (fun n => allN (fun d => implies (ltN zero d)
  (both (iffP (ltN (loss yesB n d) (loss noB n d)) (ltN (timesN 342 n) (timesN 65 d)))
  (both (iffP (eqN (loss yesB n d) (loss noB n d)) (eqN (timesN 342 n) (timesN 65 d)))
        (iffP (ltN (loss noB n d) (loss yesB n d)) (ltN (timesN 65 d) (timesN 342 n)))))))

def TieLaw : Prop :=
eqN (loss yesB 65 342) (loss noB 65 342)

def EndsLaw : Prop :=
both (ltN (loss yesB zero one) (loss noB zero one))
     (ltN (loss noB one one) (loss yesB one one))

theorem data_law : DataLaw := by
  obtain ⟨u,v,_,p⟩ := RadioOrder.counts
  exact ⟨u,v,p⟩

theorem loss_law : LossLaw := by
  intro b n d
  rfl

theorem crossing_law : CrossingLaw := by
  intro n d h
  exact RadioOrder.crossing n d h

theorem tie_law : TieLaw := by
  exact RadioOrder.tie

theorem ends_law : EndsLaw := by
  have e : ltN zero one := Nat.zero_lt_succ 0
  exact ⟨(crossing_law zero one e).1.mpr (show 342*0 < 65*1 by decide),
    (crossing_law one one e).2.2.mpr (show 65*1 < 342*1 by decide)⟩

end RepeatWeight
