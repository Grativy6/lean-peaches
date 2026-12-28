import ArrowCorners
noncomputable section
namespace MissingArrow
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
def either (p q : Prop) := p ∨ q
def neN (x y : Nat) := x≠y
def addN (x y : Nat) := x+y
def mulN (x y : Nat) := x*y
def power (k : Nat) := 2^k
def len := @List.length Nat
def nodup (xs : Names) := xs.Nodup
def containsN (i : Nat) (xs : Names) := i ∈ xs
def rangeN := List.range
def nilN : Names := []
def consN (i : Nat) (xs : Names) := i :: xs
def isClear (m i : Nat) := m.testBit i = false
def splitAt (q i j : Nat) := q.testBit i ≠ q.testBit j
abbrev Pt := Twelve.Space
abbrev Shot := Twelve.Mark
def someP (p : Pt → Prop) := ∃ x,p x
def allP (p : Pt → Prop) := ∀ x,p x
def allS (p : Shot → Prop) := ∀ t,p t
def frame := Marked.Frame
def named := Twelve.all
def tetra := Twelve.tet
def nArrows := Twelve.arrows.length
def inFrame (t : Shot) := t ∈ Twelve.arrows
def hits (a b : Pt) (m : Nat) := Twelve.chosen a b m
def eqP (x y : Pt) := x=y
def minusP (x y : Pt) := x-y
def origin (a b : Pt) := Twelve.actual a b (Twelve.just Twelve.center)
def lengthOK (a b : Pt) (t : Shot) := Twelve.norm (Twelve.actual a b t) = Twelve.target/144
def positive := 0 < Twelve.target/144
def position (m : Nat) := (1/12:ℝ) • Twelve.geom (Twelve.corner m).1
abbrev Plan := Detect.Tree
def allT (p : Plan → Prop) := ∀ t,p t
def stopQ := Detect.Tree.stop
def askQ := Detect.Tree.ask
def solves (p : Names) (t : Plan) (xs : Names) := Detect.solves p t xs = true
def depth := Detect.depth
def bill := Detect.bill

def lengths : Pt → Pt → Prop :=
  fun a b => allS (fun t => given (inFrame t) (lengthOK a b t))

def correct : Pt → Pt → Nat → Prop :=
  fun a b m => eqP (minusP (hits a b m) (origin a b)) (position m)

def legal : Nat → Prop :=
  fun m => both (ltN 0 m) (ltN m 4096)

def addsLoop : Nat → Nat → Prop :=
  fun m n => both (ltN m 64) (eqN n (addN m 4032))

def coincidences : Nat → Nat → Prop :=
  fun m n => either (eqN m n) (either (addsLoop m n) (either (addsLoop n m)
    (either (both (eqN m 1349) (eqN n 2746)) (both (eqN m 2746) (eqN n 1349)))))

def safe : Names → Nat → Prop :=
  fun lost m => allN (fun i => given (containsN i lost) (given (ltN i 12) (isClear m i)))

def reachable : Pt → Pt → Names → Nat → Prop :=
  fun a b lost m => someN (fun n => both (ltN 0 n) (both (ltN n 4096)
    (both (safe lost n) (eqP (hits a b m) (hits a b n)))))

def twoGone : Pt → Pt → Nat → Nat → Nat → Prop :=
  fun a b m i j => reachable a b (consN i (consN j nilN)) m

def fixed : Nat → Names → Prop :=
  fun n qs => both (allN (fun q => given (containsN q qs) (containsN q named)))
    (allN (fun i => given (ltN i n) (allN (fun j => given (ltN j n) (given (neN i j)
      (someN (fun q => both (containsN q qs) (splitAt q i j))))))))

def five : Names :=
  consN 2375 (consN 2405 (consN 1424 (consN 2747 (consN 31 nilN))))

def guide : Plan :=
  askQ 2405 (askQ 2747 (askQ 2375 (askQ 31 stopQ stopQ) stopQ) (askQ 1424 stopQ (askQ 31 stopQ stopQ)))
    (askQ 1424 (askQ 2747 (askQ 31 stopQ stopQ) stopQ) (askQ 31 (askQ 2375 stopQ stopQ) (askQ 2747 stopQ stopQ)))

def OriginalLaw : Prop :=
  someP (fun a => someP (fun b => both (lengths a b)
    (allN (fun m => given (containsN m named) (both (ltN 0 m)
      (both (ltN m 4096) (correct a b m)))))))

def RegisterLaw : Prop :=
  both (eqN (len named) 50) (both (nodup named) (both (eqN nArrows 12) positive))

def RealizedLaw : Prop :=
  someP (fun a => someP (fun b => frame a b))

def UniformLaw : Prop :=
  allP (fun a => allP (fun b => given (frame a b) (
    lengths a b)))

def StableLaw : Prop :=
  allP (fun a => allP (fun b => allN (fun m =>
    given (containsN m named) (
    both (legal m) (correct a b m)))))

def DistinctLaw : Prop :=
  allP (fun a => allP (fun b => given (frame a b) (
    allN (fun m => given (containsN m named) (allN (fun n =>
    given (containsN n named) (
    iffP (eqP (hits a b m) (hits a b n)) (eqN m n))))))))

def AliasesLaw : Prop :=
  allP (fun a => allP (fun b => given (frame a b) (
    allN (fun m => allN (fun n => given (ltN m 4096) (
    given (ltN n 4096) (
    iffP (eqP (hits a b m) (hits a b n)) (coincidences m n))))))))

def SurvivalLaw : Prop :=
  allP (fun a => allP (fun b => given (frame a b) (
    allL (fun lost => allN (fun m => given (containsN m named) (
    iffP (reachable a b lost m) (safe lost m)))))))

def SingleLaw : Prop :=
  allP (fun a => allP (fun b => given (frame a b) (
    allN (fun m => given (containsN m named) (allN (fun i =>
    given (ltN i 13) (
    iffP (reachable a b (consN i nilN) m) (isClear m i))))))))

def BlindLaw : Prop :=
  allP (fun a => allP (fun b => given (frame a b) (
    allN (fun m => given (containsN m named) (
    both (iffP (twoGone a b m 6 7) (twoGone a b m 8 9))
    (iffP (twoGone a b m 6 7) (twoGone a b m 10 11)))))))

def FiveLaw : Prop :=
  both (fixed 13 five) (eqN (len five) 5)

def NecessaryLaw : Prop :=
  allL (fun qs => given (fixed 12 qs) (
    someN (fun q => both (containsN q qs) (containsN q tetra))))

def MinimumLaw : Prop :=
  allL (fun qs => given (fixed 12 qs) (
    leN 5 (len qs)))

def GuideLaw : Prop :=
  both (solves named guide (rangeN 13)) (both (solves five guide (rangeN 13))
    (both (eqN (depth guide) 4) (eqN (bill guide (rangeN 13)) 49)))

def CapacityLaw : Prop :=
  allL (fun p => allT (fun t => allL (fun xs =>
    given (solves p t xs) (
    leN (len xs) (power (depth t))))))

def PriceLaw : Prop :=
  allL (fun p => allT (fun t => allL (fun xs =>
    allN (fun k => given (solves p t xs) (
    leN (mulN (addN k 1) (len xs)) (addN (bill t xs) (power k)))))))

def OptimalLaw : Prop :=
  allT (fun t => given (solves named t (rangeN 13)) (
    both (leN 4 (depth t)) (leN 49 (bill t (rangeN 13)))))

theorem original_law : OriginalLaw := by
  exact Twelve.all_corners_real

theorem register_law : RegisterLaw := by
  exact Marked.register

theorem realized_law : RealizedLaw := by
  exact Twelve.horizontal_parts

theorem uniform_law : UniformLaw := by
  intro a b h
  exact Marked.every h

theorem stable_law : StableLaw := by
  intro a b m h
  obtain ⟨x,y,_⟩ := Marked.listed h
  exact ⟨⟨x,lt_trans y (by decide : 4032 < 4096)⟩,Marked.stable a b h⟩

theorem distinct_law : DistinctLaw := by
  intro a b f m h n g
  exact Marked.different f h g

theorem aliases_law : AliasesLaw := by
  intro a b f m n x y
  exact Marked.coincide f x y

theorem survival_law : SurvivalLaw := by
  intro a b f lost m h
  exact Marked.survives f lost h

theorem single_law : SingleLaw := by
  intro a b f m h i u
  exact Marked.response f h u

theorem blind_law : BlindLaw := by
  intro a b f m h
  exact Marked.blind f h

theorem five_law : FiveLaw := by
  exact Detect.five

theorem necessary_law : NecessaryLaw := by
  intro qs h
  exact Detect.compulsory h

theorem minimum_law : MinimumLaw := by
  intro qs h
  exact Detect.minimum h

theorem guide_law : GuideLaw := by
  exact Detect.visit

theorem capacity_law : CapacityLaw := by
  intro p t xs s
  exact Detect.capacity s

theorem price_law : PriceLaw := by
  intro p t xs k s
  exact Detect.price s k

theorem optimal_law : OptimalLaw := by
  intro t s
  exact ⟨Detect.worst s,Detect.average s⟩

end MissingArrow
