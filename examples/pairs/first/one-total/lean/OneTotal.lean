import AlwaysEight
namespace OneTotal
abbrev Row := OneCount.Row
def A : Row := 0
def B : Row := 1
def C : Row := 2
def allN (p : Nat → Prop) := ∀ x,p x
def anyN (p : Nat → Prop) := ∃ x,p x
def allR (p : Row → Prop) := ∀ i,p i
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬p
def iffP (p q : Prop) := p ↔ q
def eqN (x y : Nat) := x=y
def diff (x y : Nat) := x≠y
def ltN (x y : Nat) := x<y
def leN (x y : Nat) := x≤y
def addN (x y : Nat) := x+y
def subN (x y : Nat) := x-y
def times (x y : Nat) := x*y
def modN (x y : Nat) := x%y
def minN (x y : Nat) := min x y
def power (n : Nat) := 2^n
def prime := Nat.Prime
def picks := OneCount.picks
def available := OneCount.available
def hole := Seven.left
def seen (m : Nat) (i : Row) (x : Nat) := x ∈ Seven.row m i
def source := OneCount.source
def size (_e x : Nat) := OneCount.pop x
def close := OneCount.close
def wins := OneCount.wins
def commonMod := OneCount.commonMod
def samePrimes (e : Nat) (i j : Row) := BinarySlices.Ticket.view e i = BinarySlices.Ticket.view e j
def sole (e : Nat) (i : Row) (t code : Nat) :=
  ∀ s ⊆ Finset.range (e+2),BinarySlices.mass (OneCount.weights e i) s = t ↔ s = OneCount.mask code

def top : Nat → Nat :=
  fun e => addN (times 4 (power e)) 1

def mid : Nat → Nat :=
  fun e => times 2 (power e)

def near : Nat → Nat → Nat :=
  fun e t => minN t (subN (top e) t)

def inner : Nat → Nat → Prop :=
  fun e x => both (ltN (power e) x) (both (ltN x (mid e)) (eqN (modN x 8) 1))

def good : Nat → Nat → Nat → Prop :=
  fun e x r => either (both (eqN x (mid e)) (ltN (times 2 r) e))
    (both (eqN r 0) (inner e x))

def triple : Nat → Nat → Nat → Nat → Nat → Prop :=
  fun e t a b c => both (picks e A t a) (both (picks e B t b) (picks e C t c))

def present : Nat → Nat → Prop :=
  fun e t => both (available e A t) (both (available e B t) (available e C t))

def endPair : Nat → Nat :=
  fun e => addN (mid e) 1

def plusEight : Nat → Nat :=
  fun e => addN (mid e) 8

def OriginalLaw : Prop :=
  both (samePrimes 3 A B)
    (both (sole 3 A 17 15) (both (sole 3 B 17 16) (deny (available 3 C 17))))

def ActualLaw : Prop :=
  allN (fun e => allR (fun i => allN (fun x =>
    iffP (available e i x) (seen (power e) i x))))

def LowerLaw : Prop :=
  allN (fun e => allN (fun t => given (leN t (mid e)) (
    allR (fun i => allN (fun k =>
    iffP (picks e i t k) (both (diff t (hole (power e) i))
      (eqN k (size e (source (power e) i t)))))))))

def UpperLaw : Prop :=
  allN (fun e => allN (fun t => given (leN t (mid e)) (
    allR (fun i => allN (fun k =>
    iffP (picks e i (subN (top e) t) k) (both (diff t (hole (power e) i))
      (eqN k (subN (addN e 2) (size e (source (power e) i t))))))))))

def UniqueLaw : Prop :=
  allN (fun e => allR (fun i => allN (fun t =>
    allN (fun a => allN (fun b => given (picks e i t a) (
    given (picks e i t b) (
    eqN a b)))))))

def ErrorLaw : Prop :=
  allN (fun r => allN (fun a => allN (fun b =>
    iffP (close (times 2 r) a b)
      (anyN (fun y => both (close r a y) (close r b y))))))

def MirrorLaw : Prop :=
  allN (fun e => allN (fun t => given (leN t (top e)) (
    allN (fun r =>
    iffP (wins e t r) (wins e (subN (top e) t) r)))))

def LowLaw : Prop :=
  allN (fun e => allN (fun t => given (leN 2 e) (
    given (leN t (mid e)) (allN (fun r =>
    iffP (wins e t r) (good e t r))))))

def ExactLaw : Prop :=
  allN (fun e => allN (fun t => given (leN 2 e) (
    given (leN t (top e)) (allN (fun r =>
    iffP (wins e t r) (good e (near e t) r))))))

def SharedLaw : Prop :=
  allN (fun e => allN (fun t => given (leN 2 e) (
    given (leN t (top e)) (
    iffP (both (present e t) (wins e t 0)) (inner e (near e t))))))

def PrimeLaw : Prop :=
  allN (fun e => allN (fun t => allN (fun r =>
    given (leN 2 e) (given (leN t (top e)) (given (prime t) (
    iffP (wins e t r) (either (both (eqN t (endPair e)) (ltN (times 2 r) e))
      (both (eqN r 0) (inner e t)))))))))

def OptimumLaw : Prop :=
  allN (fun e => allN (fun r => given (leN 2 e) (
    iffP (anyN (fun t => both (leN t (top e)) (wins e t r))) (ltN (times 2 r) e))))

def PivotLaw : Prop :=
  allN (fun e => given (leN 2 e) (
    both (picks e A (endPair e) (addN e 1))
      (both (picks e B (endPair e) 1) (deny (available e C (endPair e))))))

def ParityLaw : Prop :=
  allN (fun e =>
    iffP (diff (modN (addN e 1) 2) (modN 1 2)) (eqN (modN e 2) 1))

def LowestLaw : Prop :=
  allN (fun e => given (leN 2 e) (
    triple e (addN (power e) 1) e 1 2))

def FixedLaw : Prop :=
  allN (fun e => given (leN 3 e) (
    both (leN (plusEight e) (top e)) (triple e (plusEight e) 2 4 3)))

def ResidueLaw : Prop :=
  allN (fun e => allN (fun q => given (leN 3 e) (
    given (ltN 0 q) (
    iffP (commonMod e q) (leN 3 q)))))

theorem original_law : OriginalLaw := by
  obtain ⟨eq,a,b,c⟩ := BinarySlices.ways_to_seventeen
  refine ⟨eq,?_,?_,?_⟩
  · intro s h
    rw [show OneCount.mask 15 = Finset.range 4 by decide +kernel]
    exact a s h
  · intro s h
    rw [show OneCount.mask 16 = {4} by decide +kernel]
    exact b s h
  · rintro ⟨_,s,h,m,_⟩
    exact c s h m

theorem actual_law : ActualLaw := by
  exact OneCount.actual

theorem lower_law : LowerLaw := by
  intro e t h i k
  exact OneCount.lower_read h i k

theorem upper_law : UpperLaw := by
  intro e t h i k
  exact OneCount.upper_read h i k

theorem unique_law : UniqueLaw := by
  intro e i t a b u v
  exact OneCount.unique u v

theorem error_law : ErrorLaw := by
  exact OneCount.joint

theorem mirror_law : MirrorLaw := by
  intro e t h r
  exact OneCount.mirror h r

theorem low_law : LowLaw := by
  intro e t h hi r
  exact OneCount.low h hi r

theorem exact_law : ExactLaw := by
  intro e t h hi r
  exact OneCount.exact_price h hi r

theorem shared_law : SharedLaw := by
  intro e t h hi
  exact OneCount.at_least h hi

theorem prime_law : PrimeLaw := by
  intro e t r h hi p
  exact OneCount.prime_total h hi p r

theorem optimum_law : OptimumLaw := by
  intro e r h
  exact OneCount.price h r

theorem pivot_law : PivotLaw := by
  intro e h
  exact OneCount.pivot h

theorem parity_law : ParityLaw := by
  exact OneCount.pivot_binary

theorem lowest_law : LowestLaw := by
  intro e h
  exact OneCount.first h

theorem fixed_law : FixedLaw := by
  intro e h
  exact ⟨OneCount.marker_fits h,OneCount.marker_works h⟩

theorem residue_law : ResidueLaw := by
  intro e q h p
  exact OneCount.minimal h p

end OneTotal
