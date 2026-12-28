import Endpoint
noncomputable section
namespace LastFragment
abbrev Whole := ℤ
abbrev Names := List Nat
def allN (p : Nat → Prop) := ∀ i,p i
def someN (p : Nat → Prop) := ∃ i,p i
def allL (p : Names → Prop) := ∀ xs,p xs
def someL (p : Names → Prop) := ∃ xs,p xs
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def eqN (x y : Nat) := x=y
def leN (x y : Nat) := x≤y
def ltN (x y : Nat) := x<y
def mulN (x y : Nat) := x*y
def addN (x y : Nat) := x+y
def divN (x y : Nat) := x/y
def bits (x : Nat) := 2^x
def nodup (xs : Names) := xs.Nodup
def containsN (x : Nat) (xs : Names) := x∈xs
def len (xs : Names) := xs.length
def reaches := Fragments.reaches
def up (x : Nat) := (x:Whole)
def times (a b : Whole) := a*b
def plusI (a b : Whole) := a+b
def minusI (a b : Whole) := a-b
def eqI (a b : Whole) := a=b
def leI (a b : Whole) := a≤b
def ltI (a b : Whole) := a<b

def period : Whole :=
  9671406556917033397649408

def mass : Whole :=
  598566371486443418719064

def numerator : Whole :=
  61890312227474923184

def denominator : Whole :=
  1000000000000000000000

def margin : Whole :=
  8185976273242389036924928

def minimum : Whole :=
  981793567502572060797448

def landmark : Whole :=
  1000000000000000000000000

def missing : Nat → Prop :=
  fun k => allN (fun d => allL (fun xs => given (nodup xs)
    (given (allN (fun r => given (containsN r xs) (reaches k d r)))
    (leN (addN (len xs) 2) k))))

def support : Nat → Nat → Nat → Prop :=
  fun a n z => someL (fun xs => both
    (both (nodup xs) (allN (fun k => given (containsN k xs)
      (both (both (leN a k) (ltN k (addN a n))) (missing k)))))
    (eqN (len xs) z))

def strict : Nat → Nat → Prop :=
  fun n z => ltI (times numerator (up n)) (times denominator (up z))

def credit : Nat → Nat → Whole → Prop :=
  fun n z r => leI (times (up n) mass) (times period (plusI (up z) r))

def earns : Nat → Whole → Prop :=
  fun n r => ltI (times (times period r) denominator) (times (up n) margin)

def answer : Nat → Nat → Prop :=
  fun a n => someN (fun z => both (support a n z) (strict n z))

def OriginalLaw : Prop :=
  allN (fun n => given (leN (bits 149) n) (
    answer 0 n))

def DensityLaw : Prop :=
  both (eqI period (up (bits 83)))
    (eqI (times mass denominator) (plusI (times period numerator) margin))

def WindowLaw : Prop :=
  allN (fun a => allN (fun n =>
    someN (fun z => both (support a n z)
      (both (leI (times (up (divN n (bits 83))) mass) (up z)) (credit n z 831)))))

def PeriodsLaw : Prop :=
  allN (fun a => allN (fun t =>
    someN (fun z => both (support a (mulN t (bits 83)) z) (leI (times (up t) mass) (up z)))))

def SufficientLaw : Prop :=
  allN (fun n => allN (fun z => given (credit n z 831) (
    given (earns n 831) (
    strict n z))))

def CrossingLaw : Prop :=
  allN (fun n =>
    iffP (earns n 831) (leI minimum (up n)))

def UniformLaw : Prop :=
  allN (fun a => allN (fun n => given (leI minimum (up n)) (
    answer a n)))

def RoundLaw : Prop :=
  allN (fun a => allN (fun n => given (leI landmark (up n)) (
    answer a n)))

def CheckLaw : Prop :=
  both (ltI minimum landmark) (ltI landmark (up (bits 80)))

theorem original_law : OriginalLaw := by
  intro n L
  obtain ⟨z,⟨xs,N,W,E⟩,H⟩ := Fragments.initial n L
  exact ⟨z,⟨xs,⟨N,W⟩,E⟩,H⟩

theorem density_law : DensityLaw := by
  exact Fragments.arithmetic

theorem window_law : WindowLaw := by
  intro a n
  obtain ⟨z,⟨xs,N,W,E⟩,H⟩ := Fragments.interval a n
  exact ⟨z,⟨xs,⟨N,W⟩,E⟩,H⟩

theorem periods_law : PeriodsLaw := by
  intro a t
  obtain ⟨z,⟨xs,N,W,E⟩,H,_⟩ := Fragments.interval a (t*Fragments.P)
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at H
  exact ⟨z,⟨xs,⟨N,W⟩,E⟩,H⟩

theorem sufficient_law : SufficientLaw := by
  exact Fragments.sufficient

theorem crossing_law : CrossingLaw := by
  exact Fragments.charge_iff

theorem uniform_law : UniformLaw := by
  intro a n L
  obtain ⟨z,⟨xs,N,W,E⟩,H⟩ := Fragments.beyond a n L
  exact ⟨z,⟨xs,⟨N,W⟩,E⟩,H⟩

theorem round_law : RoundLaw := by
  intro a n L
  apply uniform_law a n
  exact le_trans (by decide : Fragments.cut ≤ (1000000000000000000000000:ℤ)) L

theorem check_law : CheckLaw := by
  exact Fragments.last

end LastFragment
