import TwoSlips
import SignedSites
import Report7
import MoreChecks

namespace ThirdReading
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def given (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def deny (p : Prop) := ¬p
def allN (p : Nat → Prop) := ∀ i,p i
def allB (p : Bool → Prop) := ∀ b,p b
def allZ (p : Int → Prop) := ∀ i,p i
def allE (p : Report7.Example → Prop) := ∀ s,p s
def allR (p : SevenDesk.Row → Prop) := ∀ x,p x
def allC (p : CutPairs.Cuts → Prop) := ∀ x,p x
def allS (p : SevenDesk.Site → Prop) := ∀ x,p x
def eqR (x y : SevenDesk.Row) := x=y
def leN (x y : Nat) := x≤y
def eqN (x y : Nat) := x=y
def ltN (x y : Nat) := x<y
def eqB (x y : Bool) := x=y
def eqZ (x y : Int) := x=y
def ltZ (x y : Int) := x<y
def leZ (x y : Int) := x≤y
def negZ (x : Int) := -x
def plus (x y : Int) := x+y
def natZ (x : Nat) := (x:Int)
def times (x y : Nat) := x*y
def porch := false
def dust := true
def raw := Cases7.received
def row := SevenDesk.packet
def fromTeam := Cases7.rival
def tie := Cases7.equalQ
def answer := Cases7.answer
def agrees := Cases7.agreementAt
def possible := SevenDesk.possible
def scaled := TwoSlips.Packet
def survives := Report7.survives
def sent := Report7.actual
def arrived := Report7.admits
def realShape := CutPairs.realized
def enough := SharedFault.enough
def repeated (k n : Nat) := SharedFault.succeeds k n (SharedFault.repeatBit n)
def protocol := SevenDesk.protocol
def check := SevenDesk.read
def mark := SevenDesk.mark
def direct := CutPairs.direct
def shape := CutPairs.shape
def rivalA i j := CutPairs.shape (CutPairs.porch i j)
def rivalB i j := CutPairs.shape (CutPairs.dust i j)
def damaged := CutPairs.raw
def safe := Report7.allShapes
def protects := CutPairs.protects
def distinct := SevenDesk.apart
def good := SignedSites.good
def mass := SignedSites.mass
def eqS (i j : SevenDesk.Site) := i=j
def allLists (p : List SevenDesk.Row → Prop) := ∀ gs,p gs
def smallTests := MoreChecks.tinyTest
def covers := MoreChecks.protectsAll
def separates := MoreChecks.separates
def six := MoreChecks.six
def three := MoreChecks.three
def two := MoreChecks.two
def one := MoreChecks.one

def FiguresLaw : Prop :=
  both (eqR (fromTeam porch) (row 24 64 17 54 7 47 71))
    (both (eqR (fromTeam dust) (row 22 64 17 54 7 47 73))
    (both (eqR tie (row 24 62 17 52 7 45 69))
    (both (eqZ (answer porch (fromTeam porch)) 797)
    (both (eqZ (answer dust (fromTeam dust)) 797)
    (both (eqZ (answer dust (fromTeam porch)) 783)
    (both (eqZ (answer porch tie) 765) (eqZ (answer dust tie) 765)))))))

def ExamplesLaw : Prop :=
  allE (fun e => allB (fun b => realShape (sent e b)))

def KnownLaw : Prop :=
  allR (fun x => allZ (fun q => allB (fun b => allR (fun y => allR (fun z =>
    given (possible x q b y) (given (possible x q b z) (eqR y z)))))))

def RivalLaw : Prop :=
  allB (fun b => allR (fun y => iffP (possible raw 797 b y) (eqR y (fromTeam b))))

def FractionLaw : Prop :=
  allB (fun b => allN (fun d => allN (fun j => allN (fun a =>
    given (ltN 0 d) (iffP (scaled b d j a)
      (either (both (eqB b porch) (both (eqN j 0) (eqN a (times 24 d))))
        (both (eqB b dust) (both (eqN j 6) (eqN a (times 73 d))))))))))

def CutoffLaw : Prop :=
  allZ (fun k => iffP (agrees k) (either (ltZ k 22) (leZ 24 k)))

def OriginalLaw : Prop :=
  both (deny (agrees 23)) (agrees 24)

def PrefixLaw : Prop :=
  allE (fun e => allN (fun n => allB (fun b => allR (fun y => given (leN n 3)
    (iffP (arrived e n b y) (both (survives e n b) (eqR y (sent e b))))))))

def RepeatLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 1 k) (given (leN k n) (repeated k n))))

def BitsLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 1 k) (given (leN k 3)
    (iffP (enough k n) (leN k n)))))

def AxesLaw : Prop :=
  allC (fun t => allZ (fun a => allZ (fun b => allZ (fun c => allZ (fun d =>
    given (eqZ (plus (plus (plus a b) c) d) 0)
    (eqZ (check (mark a b c d) (shape t)) (direct t a b c d)))))))

def PairsLaw : Prop :=
  allS (fun i => allS (fun j =>
    both (realShape (rivalA i j)) (both (realShape (rivalB i j))
    (both (possible (damaged i j) (answer porch (rivalA i j)) porch (rivalA i j))
    (both (possible (damaged i j) (answer porch (rivalA i j)) dust (rivalB i j))
    (both (given (eqR (rivalA i j) (rivalB i j)) (eqS i j))
      (allR (fun g => iffP (eqZ (check g (rivalA i j)) (check g (rivalB i j)))
        (eqZ (g i) (g j))))))))))

def BenchLaw : Prop :=
  allR (fun g => iffP (safe g) (protects g))

def ColumnsLaw : Prop :=
  allR (fun g => iffP (protects g) (distinct g))

def SignsLaw : Prop :=
  allZ (fun a => allZ (fun b => allZ (fun c => allZ (fun d =>
    given (eqZ (plus (plus (plus a b) c) d) 0)
    (iffP (protects (mark a b c d)) (good a b (negZ c) (negZ d)))))))

def CostLaw : Prop :=
  allZ (fun a => allZ (fun b => allZ (fun c => allZ (fun d =>
    given (eqZ (plus (plus (plus a b) c) d) 0)
    (given (protects (mark a b c d)) (leN 8 (mass a b c d)))))))

def PossibleLaw : Prop :=
  both (protects (mark 1 (negZ 2) (negZ 2) 3)) (eqN (mass 1 (negZ 2) (negZ 2) 3) 8)

def KeyLaw : Prop :=
  both (eqZ (check (mark 1 (negZ 2) (negZ 2) 3) (fromTeam porch)) 233)
    (eqZ (check (mark 1 (negZ 2) (negZ 2) 3) (fromTeam dust)) 229)

def ExistingLaw : Prop :=
  allB (fun b => distinct (protocol b))

def SmallLaw : Prop :=
  allLists (fun gs => given (smallTests gs) (separates gs))

def PanelLaw : Prop :=
  allLists (fun gs => iffP (covers gs) (separates gs))

def ChoicesLaw : Prop :=
  both (covers six) (both (covers three) (both (covers two) (covers one)))

theorem figures_law : FiguresLaw := by
  exact Cases7.figures

theorem examples_law : ExamplesLaw := by
  exact Report7.real

theorem known_law : KnownLaw := by
  exact fun _ _ _ _ _ a h => SevenDesk.unique a h

theorem rival_law : RivalLaw := by
  exact Cases7.exactly

theorem fraction_law : FractionLaw := by
  exact TwoSlips.repair_law

theorem cutoff_law : CutoffLaw := by
  exact Cases7.cutoff

theorem original_law : OriginalLaw := by
  change ¬Cases7.agreementAt 23 ∧ Cases7.agreementAt 24
  rw [Cases7.cutoff,Cases7.cutoff]
  decide

theorem prefix_law : PrefixLaw := by
  exact Report7.matrix

theorem repeat_law : RepeatLaw := by
  exact fun _ _ a h => SharedFault.repeated a h

theorem bits_law : BitsLaw := by
  exact fun _ _ a h => SharedFault.price a h

theorem axes_law : AxesLaw := by
  exact CutPairs.physical

theorem pairs_law : PairsLaw := by
  exact CutPairs.rivals

theorem bench_law : BenchLaw := by
  exact Report7.test

theorem columns_law : ColumnsLaw := by
  exact CutPairs.exactly

theorem signs_law : SignsLaw := by
  exact fun _ _ _ _ h => SignedSites.rule h

theorem cost_law : CostLaw := by
  exact fun _ _ _ _ h k => SignedSites.lower h k

theorem possible_law : PossibleLaw := by
  exact SignedSites.new_plan

theorem key_law : KeyLaw := by
  exact Report7.key

theorem existing_law : ExistingLaw := by
  exact SevenDesk.designs

theorem small_law : SmallLaw := by
  exact MoreChecks.necessary

theorem panel_law : PanelLaw := by
  exact MoreChecks.price

theorem choices_law : ChoicesLaw := by
  exact MoreChecks.examples

end ThirdReading
