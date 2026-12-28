import TinyNo

namespace SmallWithdrawal

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def plusN (a b : Nat) := a+b
def minusN (a b : Nat) := a-b
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def zero := 0
def two := 2
def yesB := true
def noB := false
def lost (k : Nat) := TinyNo.Choice.weight k .withdrawn
def total (k : Nat) (acted pick : Bool) := TinyNo.Choice.side k acted pick

def TallyLaw : Prop :=
allN (fun k =>
  both (eqN (total k noB yesB) (plusN k two))
  (both (eqN (total k noB noB) (nextN k))
  (both (eqN (total k yesB yesB) k)
        (eqN (total k yesB noB) (nextN k)))))

def TinyLaw : Prop :=
allN (fun k =>
  both (ltN (timesN k (lost k)) (plusN (total k noB yesB) (total k noB noB)))
  (both (ltN (total k noB noB) (total k noB yesB))
        (ltN (total k yesB yesB) (total k yesB noB))))

def FlipLaw : Prop :=
allN (fun a => allN (fun b => allN (fun x => allN (fun y =>
  implies (leN x a) (implies (leN y b)
    (iffP (both (ltN b a) (ltN (minusN a x) (minusN b y)))
          (both (ltN b a) (ltN (plusN a y) (plusN b x)))))))))

def TieLaw : Prop :=
allN (fun a => allN (fun b => allN (fun x => allN (fun y =>
  implies (leN x a) (implies (leN y b)
    (iffP (both (leN b a) (ltN (minusN a x) (minusN b y)))
          (both (leN b a) (ltN (plusN a y) (plusN b x)))))))))

def MinimumLaw : Prop :=
allN (fun a => allN (fun b => allN (fun x => allN (fun y =>
  implies (ltN b a) (implies (ltN (minusN a x) (minusN b y)) (leN two (plusN x y)))))))

def FractionLaw : Prop :=
allN (fun s => allN (fun r => allN (fun u => allN (fun v =>
  implies (leN u s) (implies (leN v r)
    (both (leN (timesN (plusN u v) s) (plusN (timesN u (plusN s r)) (timesN r s)))
          (leN (timesN u (plusN s r)) (plusN (timesN (plusN u v) s) (timesN r s)))))))))

def SharpLaw : Prop :=
allN (fun s => allN (fun r =>
  eqN (timesN (plusN zero r) s) (plusN (timesN zero (plusN s r)) (timesN r s))))

theorem tally_law : TallyLaw := by
  exact TinyNo.Choice.tally

theorem tiny_law : TinyLaw := by
  exact TinyNo.Choice.tiny_strict_change

theorem flip_law : FlipLaw := by
  intro a b x y hx hy
  exact TinyNo.Choice.strict_flip hx hy

theorem tie_law : TieLaw := by
  intro a b x y hx hy
  exact TinyNo.Choice.tie_to_a hx hy

theorem minimum_law : MinimumLaw := by
  intro a b x y before after
  exact TinyNo.Choice.strict_minimum before after

theorem fraction_law : FractionLaw := by
  intro s r u v hu hv
  exact TinyNo.Choice.fraction_bound hu hv

theorem sharp_law : SharpLaw := by
  exact TinyNo.Choice.fraction_sharp

end SmallWithdrawal
