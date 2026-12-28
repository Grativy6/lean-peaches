import FirstWidths
noncomputable section
namespace MissingBlocks
open Stripes Stripes.SquareTest Stripes.Expansion
set_option maxRecDepth 24000

def allN (p : Nat → Prop) := ∀ i,p i
def someN (p : Nat → Prop) := ∃ i,p i
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def eqN (x y : Nat) := x=y
def neN (x y : Nat) := x≠y
def leN (x y : Nat) := x≤y
def ltN (x y : Nat) := x<y
def addN (x y : Nat) := x+y
def mulN (x y : Nat) := x*y
def subN (x y : Nat) := x-y
def divN (x y : Nat) := x/y
def remN (x y : Nat) := x%y
def power (i : Nat) := 2^i
def logN := Nat.log2
def divides (x y : Nat) := x∣y
def negP (p : Prop) := ¬p
def full := SideBySide.both
def source := Handoff.Supplied
def countLe := SideBySide.countLe
def pass := Spacing.Test
def joint := Spacing.Joint
def build := Spacing.build
def several := Spacing.Several
def band (m s : Nat) := 2^(m-s)

def reach : Nat → Nat → Nat :=
  fun m q => power (addN (subN m q) 1)

def spacing : Nat → Nat → Nat → Prop :=
  fun r s z => both (leN (addN (addN s 2) (mulN 2 r)) z)
    (ltN (addN (power s) (mulN 2 r)) (addN z s))

def possible : Nat → Nat → Nat → Nat → Nat → Prop :=
  fun m q r s z => both (leN (addN q (mulN 2 r)) s)
    (both (spacing r s z) (leN z (logN m)))

def TwinsLaw : Prop :=
  allN (fun m => allN (fun t => given (leN 28 m) (
    given (leN t (band m (logN m))) (given (source m (logN m)) (
    full m t)))))

def SecondLaw : Prop :=
  allN (fun m => given (leN 28 m) (given (source m (logN m)) (
    countLe m (logN m) (power (addN (logN m) 1)))))

def DigitLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun t =>
    allN (fun r => given (leN 28 m) (given (leN 2 q) (
    given (leN q (logN m)) (given (leN t (reach m q)) (given (source m q) (
    given (divides (power r) t) (given (negP (full m t)) (
    someN (fun s => pass m q r t s))))))))))))

def MultiplesLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun t =>
    allN (fun r => given (leN 28 m) (given (leN 2 q) (
    given (leN q (logN m)) (given (leN t (reach m q)) (given (source m q) (
    given (divides (power r) t) (given (ltN (logN m) (addN q (mulN 2 r))) (
    full m t)))))))))))

def SmallLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun t =>
    given (leN 28 m) (given (leN 2 q) (given (leN q (logN m)) (
    given (leN t (reach m q)) (given (source m q) (given (leN t (power (power q))) (
    full m t)))))))))

def FirstWidthsLaw : Prop :=
  allN (fun m => allN (fun t => given (leN 28 m) (
    given (ltN m (addN (power (logN m)) (logN m))) (given (source m (logN m)) (given (leN t (reach m (logN m))) (
    full m t))))))

def FloorLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun r =>
    allN (fun t => allN (fun s => given (pass m q r t s) (
    ltN (power (addN (subN m (logN m)) (mulN 2 r))) t))))))

def LongerLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun t =>
    allN (fun r => given (leN 28 m) (given (leN 2 q) (
    given (leN q (logN m)) (given (leN t (reach m q)) (given (source m q) (
    given (divides (power r) t) (given (leN t (power (addN (subN m (logN m)) (mulN 2 r)))) (
    full m t)))))))))))

def SpacingLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun r =>
    allN (fun s => allN (fun z => given (leN 28 m) (
    given (leN 2 q) (
    iffP (someN (fun t => joint m q r t s z)) (possible m q r s z))))))))

def AttainLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun r =>
    allN (fun s => allN (fun z => given (leN 28 m) (
    given (leN 2 q) (given (possible m q r s z) (
    joint m q r (build m r s z) s z))))))))

def CapacityLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun r =>
    given (leN 28 m) (given (leN 2 q) (
    iffP (several m q r) (both (leN (addN (addN q (mulN 4 r)) 2) (logN m))
      (ltN (power (addN q (mulN 2 r))) (addN (logN m) q))))))))

def EvenLaw : Prop :=
  allN (fun m => given (leN 28 m) (
    iffP (several m 2 1) (leN (power 15) m)))

theorem twins_law : TwinsLaw := by
  intro m t late fit _
  exact (SideBySide.exact m t).mpr (Stripes.Expansion.twins late fit)

theorem second_law : SecondLaw := by
  intro m late _
  exact SideBySide.from_count late

theorem digit_law : DigitLaw := by
  intro m q t r late lo hi fit _ bits no
  exact Stripes.SquareTest.digit_test late lo hi fit bits (fun h => no ((SideBySide.exact _ _).mpr h))

theorem multiples_law : MultiplesLaw := by
  intro m q t r late lo hi fit _ bits short
  exact (SideBySide.exact _ _).mpr (Stripes.SquareTest.multiples_full late lo hi fit bits short)

theorem small_law : SmallLaw := by
  intro m q t late lo hi fit _ bound
  exact SideBySide.cover late lo hi fit bound

theorem first_widths_law : FirstWidthsLaw := by
  intro m t late bound _ fit
  exact SideBySide.early_band late bound fit

theorem floor_law : FloorLaw := by
  intro m q r t s h
  exact Spacing.start_at h

theorem longer_law : LongerLaw := by
  intro m q t r late lo hi fit _ bits cap
  exact (SideBySide.exact _ _).mpr (Spacing.longer late lo hi fit bits cap)

theorem spacing_law : SpacingLaw := by
  intro m q r s z late lo
  exact Spacing.sharp late lo

theorem attain_law : AttainLaw := by
  rintro m q r s z late lo ⟨a,b,c⟩
  exact Spacing.attain late lo a b c

theorem capacity_law : CapacityLaw := by
  intro m q r late lo
  exact Spacing.first_two late lo

theorem even_law : EvenLaw := by
  intro m late
  exact Spacing.first_even late

theorem supplied (m q : ℕ) (late : 28≤m) (lo : 2≤q) (hi : q≤m.log2) : source m q :=
  Handoff.actual late lo hi

theorem discharge (m : ℕ) (late : 28≤m) :
    (∀ t, t≤band m m.log2 → full m t) ∧ countLe m m.log2 (2^(m.log2+1)) ∧
    (∀ q t r, 2≤q → q≤m.log2 → t≤reach m q → 2^r∣t →
      ¬ full m t → ∃ s, pass m q r t s) := by
  have a := (Stripes.Expansion.covers late).1
  have w := supplied m m.log2 late (by omega) le_rfl
  exact ⟨fun t h => twins_law m t late h w,second_law m late w,
    fun q t r lo hi fit => digit_law m q t r late lo hi fit (supplied m q late lo hi)⟩

open Stripes.Center Stripes.Slide in
theorem finite_test {m b t : ℕ} (late : 28≤m) (small : b≤1) (fit : t≤2^(m-1))
    (loss : ¬WordCount.complete (row b m t)) :
    ∃ a i w u : ℕ, 4 ≤ i ∧ i < 2^(m.log2+1) ∧
      0 < w ∧ w < 2^(i.log2-1) ∧ 0 < u ∧
      t=2^(m-i.log2)*w+u ∧ 2^i*u < (1+b*i)*t ∧
      lastIndex m.log2 < a ∧ a ≤ row b m t ∧ (1+b*i)*(a-i)=2^(m+i)*u ∧
      High (priceAt m.log2 i.log2 b i*(u:ℚ)^2-w) (↑(m-i.log2:ℕ)) ∧
      Higher (row b m t) m a :=
  SideBySide.survey late small fit loss

end MissingBlocks
