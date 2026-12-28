import CommonFilter
noncomputable section
namespace ThreeMultipliers
open Window.Warning Window.K Window.Cofactor
set_option maxRecDepth 65536
abbrev Names := List Nat
def allN (p : Nat → Prop) := ∀ i,p i
def allL (p : Names → Prop) := ∀ xs,p xs
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def iffP (p q : Prop) := p ↔ q
def eqN (x y : Nat) := x=y
def neN (x y : Nat) := x≠y
def leN (x y : Nat) := x≤y
def ltN (x y : Nat) := x<y
def remN (x y : Nat) := x%y
def mulN (x y : Nat) := x*y
def prime := Nat.Prime
def product (a p e : Nat) := a*p^e
def power (n b : Nat) := ways n 16=2^b
def label (b a : Nat) := b%Window.Hundred.ceiling=a
def far := Far 16 32
def inputs := Filtered.Inputs
def primary := Window.Inside.PrimeHit
def pureHit := Window.Signs.PowerHit
def later := continuation
def low (n i : Nat) := n%16=i
def small (n i : Nat) := n%6435=i
def special (n : Nat) := n%6435=6033
def len := @List.length Nat
def distinct (xs : Names) := xs.Nodup
def containsN (n : Nat) (xs : Names) := n∈xs
def pairFits := works
def changes := ∀ x y : Fin 4, adaptive (location x)=adaptive (location y) → x=y
def readFixed (x y i j : Nat) := rigid x i j=rigid y i j
def readAdaptive (x y : Nat) := adaptive x=adaptive y

def after : Nat → Nat → Nat → Nat → Prop :=
  fun n a p e => both (ltN 33 n) (both (prime p) (both (ltN 0 e) (power n (product a p e))))

def allLater : Names → Prop :=
  fun xs => allN (fun n => given (containsN n xs) (later n))

def PrimeLaw : Prop :=
  given (inputs) (allN (fun x => allN (fun y =>
    given (primary x) (given (primary y) (
    eqN x y)))))

def FirstLaw : Prop :=
  pureHit 33

def PureLaw : Prop :=
  allN (fun n => given (pureHit n) (given (neN n 33) (
    both (low n 1) (small n 1))))

def NoSecondLaw : Prop :=
  given (inputs) (allN (fun x => allN (fun y =>
    given (pureHit x) (given (neN x 33) (given (pureHit y) (
    given (neN y 33) (
    eqN x y)))))))

def ThirdLaw : Prop :=
  allN (fun n => given (pureHit n) (
    iffP (eqN (remN n 3) 0) (eqN n 33)))

def OldLabelLaw : Prop :=
  allN (fun n => allN (fun a => allN (fun p =>
    allN (fun e => given (leN 1 a) (given (leN a 3) (
    given (after n a p e) (
    both (ltN 100 p) (label (product a p e) a))))))))

def ThreeResiduesLaw : Prop :=
  allN (fun n => allN (fun b => given (power n b) (
    given (label b 2) (
    either (eqN (remN n 25) 2) (either (eqN (remN n 25) 6) (eqN (remN n 25) 10))))))

def DoubledLaw : Prop :=
  allN (fun n => allN (fun p => allN (fun e =>
    given (after n 2 p e) (
    both (either (low n 2) (low n 10)) (small n 2)))))

def TripledLaw : Prop :=
  allN (fun n => allN (fun p => allN (fun e =>
    given (after n 3 p e) (
    both (low n 3) (either (small n 3) (special n))))))

def LargeLaw : Prop :=
  allN (fun n => allN (fun p => allN (fun e =>
    given (after n 32 p e) (given (far p) (
    both (low n 1) (small n 33))))))

def FourLaw : Prop :=
  given (inputs) (allL (fun xs => given (distinct xs) (
    given (allLater xs) (
    leN (len xs) 4))))

def ShortPairLaw : Prop :=
  allN (fun i => allN (fun j => given (leN i j) (
    given (ltN j 11) (
    iffP (pairFits i j) (both (eqN i 0) (eqN j 10))))))

def TwoStepsLaw : Prop :=
  changes

def EarliestLaw : Prop :=
  given (inputs) (allN (fun x => allN (fun y =>
    given (later x) (given (later y) (
    iffP (readFixed x y 0 10) (eqN x y))))))

def ChangingLaw : Prop :=
  given (inputs) (allN (fun x => allN (fun y =>
    given (later x) (given (later y) (
    iffP (readAdaptive x y) (eqN x y))))))

theorem prime_law : PrimeLaw := by
  intro _ x y u v
  exact @Window.Inside.at_most_one x (Filtered.plain x u) y (Filtered.plain y v)

theorem first_law : FirstLaw := by
  exact Window.Signs.first

theorem pure_law : PureLaw := by
  intro n h off
  exact Window.Signs.ending h off

theorem no_second_law : NoSecondLaw := by
  intro _ x y h i j k
  exact @Window.Signs.no_second x ⟨h,i⟩ y ⟨j,k⟩

theorem third_law : ThirdLaw := by
  intro n h
  exact Nat.dvd_iff_mod_eq_zero.symm.trans (Window.Signs.read_one h)

theorem old_label_law : OldLabelLaw := by
  rintro n a p e lo hi ⟨late,pr,ne,h⟩
  exact Filtered.prime_and_label late lo hi pr ne h

theorem three_residues_law : ThreeResiduesLaw := by
  intro n b eq h
  exact Filtered.three_residues eq h

theorem doubled_law : DoubledLaw := by
  rintro n p e ⟨h,pr,ne,v⟩
  exact (Filtered.landing n h 2 p e (by decide) (by decide) pr ne v).2.2.2.2.1 rfl

theorem tripled_law : TripledLaw := by
  rintro n p e ⟨h,pr,ne,v⟩
  exact (Filtered.landing n h 3 p e (by decide) (by decide) pr ne v).2.2.2.2.2 rfl

theorem large_law : LargeLaw := by
  rintro n p e ⟨h,pr,_,v⟩ f
  change 33<n at h
  have w := return33 (n:=n) (e:=e) pr f (by omega) (by omega) v
  exact ⟨w.1,w.2.1⟩

theorem four_law : FourLaw := by
  intro _ xs h g
  exact Filtered.four xs h g

theorem short_pair_law : ShortPairLaw := by
  intro i j le bound
  exact no_early ⟨i,Nat.lt_of_le_of_lt le bound⟩ ⟨j,bound⟩ le

theorem two_steps_law : TwoStepsLaw := by
  exact Window.Cofactor.two_steps

theorem earliest_law : EarliestLaw := by
  intro _ x y h g
  exact Window.Cofactor.earliest h g

theorem changing_law : ChangingLaw := by
  intro _ x y h g
  exact Window.Cofactor.changing h g

theorem supplied :
    (∀ x y, primary x → primary y → x=y) ∧
    (∀ x y, pureHit x → x≠33 → pureHit y → y≠33 → x=y) ∧
    (∀ xs, distinct xs → allLater xs → len xs≤4) ∧
    (∀ x y, later x → later y → (readFixed x y 0 10 ↔ x=y)) ∧
    (∀ x y, later x → later y → (readAdaptive x y ↔ x=y)) :=
  ⟨prime_law Filtered.supply,no_second_law Filtered.supply,four_law Filtered.supply,
    earliest_law Filtered.supply,changing_law Filtered.supply⟩

end ThreeMultipliers
