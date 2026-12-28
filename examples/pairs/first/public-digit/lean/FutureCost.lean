import SeparateCosts
import TwoStarts
import EdgeRule
import LampClock
import SevenTicks

noncomputable section
namespace FutureCost
open Window.K Window.Warning Window.Cover Window.Samples
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def allN (p : ℕ → Prop) := ∀ n,p n
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def iffP (p q : Prop) := p ↔ q
def given (p q : Prop) := p → q
def deny (p : Prop) := ¬p
def eqN (a b : ℕ) := a=b
def leN (a b : ℕ) := a≤b
def ltN (a b : ℕ) := a<b
def inc (a : ℕ) := a+1
def addN (a b : ℕ) := a+b
def subN (a b : ℕ) := a-b
def timesN (a b : ℕ) := a*b
def cap (b : ℕ) := 2^b
def ends (j y : ℕ) := 2^j ∣ y
def futures (k b d y : ℕ) := (PriceKit.possible k b d y).card
def privateCost := PriceKit.cost
def lampCost := PriceKit.glow
def sameWidth := Window.Cover.Given
def splits := TwoStarts.splits
def mixed := TwoStarts.singles.card
def locked (y : ℕ) := (TwoStarts.doubles y).card
def block (m : ℕ) := 2^(m+1)
def digit := FlipDigits.digit
def border := EdgeRule.border
def atOrder := EdgeRule.level
def onBranch (k m a n b y : ℕ) := Window.Census.count k (m+1) a n b y
def accepts := Window.Census.yes
def missing (k m a n t : ℕ) :=
  ¬ ways (n+EdgeRule.gap m a*t) k ≡ EdgeRule.missing k a n [MOD 2^(border a+2)]
def numberWindow := SevenTicks.solves
def lightWindow := LampClock.tells
def flash := LampClock.flash
def within (n q : ℕ) := n%q

def valid : Nat → Nat → Prop :=
  fun m k => both (leN (block m) k) (ltN k (timesN 2 (block m)))

def hit : Nat → Nat → Nat → Prop :=
  fun k m n => allN (fun j => leN (digit (subN k (block m)) j)
    (digit (subN (addN n (cap m)) 1) j))

def full : Nat → Nat → Nat → Nat → Prop :=
  fun k m a n => allN (fun b => allN (fun y => given (leN (border a) b)
    (eqN (onBranch k m a n b y)
      (timesN (cap (subN (border a) a)) (accepts k (border a) y n)))))

def steady : Nat → Nat → Nat → Nat → Prop :=
  fun k j count bits => allN (fun b => allN (fun y => allN (fun c =>
    given (leN j b) (given (ends j y) (both (eqN (futures k b b y) count)
      (iffP (sameWidth k b y c) (leN bits c)))))))

def RecordLaw : Prop :=
  allN (fun k => allN (fun b => allN (fun d => allN (fun y => allN (fun c =>
    given (ltN 0 k) (given (ltN 0 d)
      (iffP (privateCost k b d y c) (leN (futures k b d y) (cap c)))))))))

def LampLaw : Prop :=
  allN (fun k => allN (fun b => allN (fun d => allN (fun y => allN (fun c =>
    given (ltN 0 k) (given (ltN 0 d)
      (iffP (lampCost k b d y c) (privateCost k b d y c))))))))

def DirectionLaw : Prop :=
  allN (fun k => allN (fun b => allN (fun d => allN (fun y =>
    given (ltN 0 k) (given (ltN 0 d)
      (both (leN (futures k (inc b) d y) (futures k b d y))
        (both (leN (futures k b d y) (futures k b (inc d) y))
          (leN (futures k b (inc d) y) (timesN 2 (futures k b d y))))))))))

def PriceLaw : Prop :=
  allN (fun k => allN (fun b => allN (fun d => allN (fun y => allN (fun c =>
    given (ltN 0 k) (given (ltN 0 d)
      (both (given (privateCost k b d y c) (privateCost k (inc b) d y c))
        (both (given (privateCost k b (inc d) y c) (privateCost k b d y c))
          (given (privateCost k b d y c) (privateCost k b (inc d) y (inc c)))))))))))

def OriginalLaw : Prop :=
  allN (fun c =>
    both (iffP (sameWidth 14 11 0 c) (leN 7 c))
     (both (iffP (sameWidth 14 12 0 c) (leN 6 c)) (iffP (sameWidth 14 12 2048 c) (leN 8 c))))

def CountLaw : Prop :=
  both (eqN (futures 14 11 11 0) 124) (both (eqN (futures 14 11 12 0) 248)
    (both (eqN (futures 14 12 11 0) 31) (both (eqN (futures 14 12 12 0) 60)
      (both (eqN (futures 14 12 11 2048) 95) (eqN (futures 14 12 12 2048) 188)))))

def SixLaw : Prop :=
  allN (fun c =>
    both (iffP (privateCost 14 11 11 0 c) (leN 7 c))
     (both (iffP (privateCost 14 11 12 0 c) (leN 8 c))
      (both (iffP (privateCost 14 12 11 0 c) (leN 5 c))
       (both (iffP (privateCost 14 12 12 0 c) (leN 6 c))
        (both (iffP (privateCost 14 12 11 2048 c) (leN 7 c))
              (iffP (privateCost 14 12 12 2048 c) (leN 8 c)))))))

def TransferLaw : Prop :=
  both (eqN mixed 2) (both (eqN (locked 0) 29) (eqN (locked 2048) 93))

def NamesLaw : Prop :=
  allN (fun n => iffP (splits n)
    (either (eqN n (addN (timesN 10 1024) 8)) (eqN n (addN (timesN 13 1024) 7))))

def ZeroLaw : Prop :=
  steady 14 12 60 6

def ThreeLaw : Prop :=
  steady 3 6 17 5

def SevenLaw : Prop :=
  steady 7 9 167 8

def EighteenLaw : Prop :=
  steady 18 10 168 8

def DoubleLaw : Prop :=
  allN (fun k => allN (fun m => allN (fun a => allN (fun n =>
    given (valid m k) (given (atOrder k m a n (border a))
      (iffP (atOrder k m (inc a) n (inc (border a))) (deny (hit k m n))))))))

def EdgeLaw : Prop :=
  allN (fun k => allN (fun m => allN (fun a => allN (fun n =>
    given (valid m k) (given (atOrder k m a n (border a))
      (iffP (full k m a n) (deny (hit k m n))))))))

def AbsentLaw : Prop :=
  allN (fun k => allN (fun m => allN (fun a => allN (fun n =>
    given (valid m k) (given (atOrder k m a n (border a))
      (given (hit k m n) (allN (fun t => missing k m a n t))))))))

def PairLaw : Prop :=
  both (both (atOrder 3 0 0 5 1) (deny (full 3 0 0 5)))
    (both (atOrder 14 2 0 17 1) (full 14 2 0 17))

def TurnLaw : Prop :=
  allN (fun n => iffP
    (deny (iffP (flash n) (flash (addN n (timesN 16 1024)))))
    (splits (within n (timesN 16 1024))))

def LampWindowLaw : Prop :=
  allN (fun t => iffP (lightWindow t) (leN (inc (timesN 13 1024)) t))

def NumericLaw : Prop :=
  allN (fun d => allN (fun t => given (leN 9 d)
    (iffP (numberWindow d t) (leN 7 t))))

def PrecisionLaw : Prop :=
  allN (fun d => iffP (numberWindow d 7) (leN 9 d))

theorem record_law : RecordLaw := by
  intro k b d y c p q
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl _ q)
  | succ d => exact PriceKit.cost_iff k b d y c p

theorem lamp_law : LampLaw := by
  intro k b d y c p q
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl _ q)
  | succ d => exact PriceKit.glow_iff k b d y c p

theorem direction_law : DirectionLaw := by
  intro k b d y _ _
  exact ⟨SeparateCosts.publicDigit k b d y,SeparateCosts.future k b d y⟩

theorem price_law : PriceLaw := by
  exact SeparateCosts.price

theorem original_law : OriginalLaw := by
  exact Window.Census.twelve_cost

theorem count_law : CountLaw := by
  exact TwoWidths.six_counts

theorem six_law : SixLaw := by
  exact TwoWidths.six_costs

theorem transfer_law : TransferLaw := by
  obtain ⟨a,b,c⟩ := Window.Census.allocation
  exact ⟨a,(TwoStarts.twice 0).trans b,(TwoStarts.twice 2048).trans c⟩

theorem names_law : NamesLaw := by
  exact TwoStarts.addresses

theorem zero_law : ZeroLaw := by
  intro b y c h e
  obtain ⟨x,z⟩ := Window.Census.fourteen_permanent b y c h e
  exact ⟨(congrArg Finset.card (PriceKit.diagonal 14 b y (by decide))).trans x,z⟩

theorem three_law : ThreeLaw := by
  intro b y c h e
  obtain ⟨x,z⟩ := Window.Census.three_permanent b y c h e
  exact ⟨(congrArg Finset.card (PriceKit.diagonal 3 b y (by decide))).trans x,z⟩

theorem seven_law : SevenLaw := by
  intro b y c h e
  obtain ⟨x,z⟩ := Window.Census.seven_permanent b y c h e
  exact ⟨(congrArg Finset.card (PriceKit.diagonal 7 b y (by decide))).trans x,z⟩

theorem eighteen_law : EighteenLaw := by
  intro b y c h e
  obtain ⟨x,z⟩ := Window.Census.eighteen_permanent b y c h e
  exact ⟨(congrArg Finset.card (PriceKit.diagonal 18 b y (by decide))).trans x,z⟩

theorem double_law : DoubleLaw := by
  intro k m a n h
  exact EdgeRule.double k m a n h.1 h.2

theorem edge_law : EdgeLaw := by
  intro k m a n h
  exact EdgeRule.exact_rule k m a n h.1 h.2

theorem absent_law : AbsentLaw := by
  intro k m a n h
  exact EdgeRule.absent k m a n h.1 h.2

theorem pair_law : PairLaw := by
  have read (n k : ℕ) : ways n k=(along n k).2 := by rw [along_exact]
  have u : EdgeRule.level 3 0 0 5 1 := by
    rw [EdgeRule.level_iff]
    simp only [EdgeRule.gap,stride,Window.Samples.slope,read,Nat.ModEq]
    decide +kernel
  have v : EdgeRule.level 14 2 0 17 1 := by
    rw [EdgeRule.level_iff]
    simp only [EdgeRule.gap,stride,Window.Samples.slope,read,Nat.ModEq]
    decide +kernel
  have bad : hit 3 0 5 := (FlipDigits.marker_iff 0 3 5).mp (by decide)
  have ok : ¬ hit 14 2 17 := by
    intro h
    exact (by decide : ¬ FlipDigits.digit 6 1 ≤ FlipDigits.digit 20 1) (h 1)
  exact ⟨⟨u,fun q => (edge_law 3 0 0 5 ⟨by unfold leN block;decide,by unfold ltN timesN block;decide⟩ u).mp q bad⟩,
         v,(edge_law 14 2 0 17 ⟨by unfold leN block;decide,by unfold ltN timesN block;decide⟩ v).mpr ok⟩
theorem turn_law : TurnLaw := by
  intro n
  change (¬(LampClock.flash n ↔ LampClock.flash (n+16384))) ↔ TwoStarts.splits (n%16384)
  rw [LampClock.half,TwoStarts.addresses,not_not]

theorem lamp_window_law : LampWindowLaw := by
  exact LampClock.exact_window

theorem numeric_law : NumericLaw := by
  exact SevenTicks.ticks

theorem precision_law : PrecisionLaw := by
  exact SevenTicks.exact_precision

end FutureCost
