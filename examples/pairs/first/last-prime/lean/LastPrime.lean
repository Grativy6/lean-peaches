import FullWidth
noncomputable section
namespace LastPrime
set_option exponentiation.threshold 8192
set_option maxRecDepth 65536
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
def negP (p : Prop) := ¬ p
def remN (x y : Nat) := x%y
def prime := Nat.Prime
def divides (x y : Nat) := x∣y
def period := Nat.lcmUpto
def count (n : Nat) := Window.K.ways n 16
def pascal (n : Nat) := ∑ j ∈ Finset.range 17, n.choose j
abbrev Wide := Nat
def eqW (u v : Wide) := u=v
def ltW (u v : Wide) := u<v
def addW (u v : Wide) := u+v
def modW (u v : Wide) := u%v
def dividesW (u v : Wide) := v%u=0
def bits (n : Nat) : Wide := 2^n
def wideCount (n : Nat) : Wide := count n
def subN (a b : Nat) := a-b
def whole (z : Wide) := z
def atRow := SplitTicket.atRow
def best := SplitTicket.best
def samples := SplitTicket.samples.map atRow
def howMany (q : Nat) := (Window.Prefix.primes q 16).card

def passes : Nat → Nat → Nat → Prop :=
  fun q n b => allN (fun p => given (prime p) (given (ltN 16 p) (given (leN p q)
    (eqN (remN (count n) p) (remN (power b) p)))))

def old : Nat → Prop :=
  fun a => either (leN a 16) (eqN a 32)

def forced : Nat → Nat → Prop :=
  fun q k => allN (fun n => allN (fun b =>
    given (passes q n b) (old (remN b (period k)))))

def reaches : Nat → Nat → Nat → Prop :=
  fun q k a => someN (fun n => someN (fun b =>
    both (passes q n b) (eqN (remN b (period k)) a)))

def ends : Nat → Prop :=
  fun k => both (leN 71 k) (leN k 82)

def cutoff : Nat :=
  whole 11503

def prior : Nat :=
  whole 11502

def exception : Nat → Nat :=
  fun k => remN (whole 37002008445610036842837247278254416) (period k)

def picked : Nat :=
  whole 71270956347639663183344833735945298490015588005028887247722737190794347750096912

def target : Wide :=
  bits 4200

def roof : Nat → Wide :=
  fun h => addW target (bits (subN 4200 h))

def wrong : Nat → Nat → Nat → Nat → Prop :=
  fun q n h d => both (passes q n 4200) (both (ltN 16 n) (both (leN h 4200)
    (both (ltW target (wideCount n)) (both (ltW (wideCount n) (roof h))
      (eqW (modW (wideCount n) (bits d)) (modW target (bits d)))))))

def everySplit : Nat → Nat → Prop :=
  fun q w => allN (fun h => allN (fun d => given (leN (addN h d) w)
    (someN (fun n => wrong q n h d))))

def low : Nat → Nat → Prop :=
  fun n d => both (passes 82 n 4200)
    (both (ltW target (wideCount n)) (dividesW (bits d) (wideCount n)))

def reads : Nat → Nat → Nat → Prop :=
  fun n h d => both (low n d) (both (leN h 4200) (ltW (wideCount n) (roof h)))

def yesAt : Nat → Nat → Prop :=
  fun h d => someN (fun n => reads n h d)

def serves : Names → Prop :=
  fun xs => allN (fun d => given (leN d 166)
    (someN (fun n => both (containsN n xs) (reads n (subN 166 d) d))))

def countFrom : Nat → Prop :=
  fun q => allN (fun n => allN (fun b => given
    (allN (fun p => given (prime p) (given (ltN 16 p) (given (leN p q)
      (eqN (remN (pascal n) p) (remN (power b) p)))))) (old (remN b (period 71)))))

def OriginalLaw : Prop :=
  everySplit 82 166

def PrimePriceLaw : Prop :=
  allN (fun q =>
    iffP (everySplit q 166) (ltN q 83))

def SeventeenthLaw : Prop :=
  both (eqN (howMany 82) 16) (eqN (howMany 83) 17)

def ImpossibleLaw : Prop :=
  allN (fun n =>
    neN (remN (count n) 83) (remN (power 4200) 83))

def FixedRowLaw : Prop :=
  allN (fun d => given (leN d 166) (
    iffP (reads picked (subN 166 d) d) (both (leN 76 d) (leN d 84))))

def BudgetLaw : Prop :=
  allN (fun w =>
    iffP (everySplit 82 w) (leN w 184))

def TwoGapsLaw : Prop :=
  allN (fun d => given (leN d 185) (
    iffP (negP (yesAt (subN 185 d) d)) (either (eqN d 21) (eqN d 117))))

def NearestLaw : Prop :=
  allN (fun d => given (leN d 184) (
    both (reads (atRow d) (best d) d)
    (both (allN (fun n => given (low n d) (leN (atRow d) n)))
      (allN (fun h => iffP (yesAt h d) (leN h (best d)))))))

def SpanLaw : Prop :=
  allN (fun n => allN (fun i => allN (fun j =>
    given (leN i 166) (given (leN j 166) (given (reads n (subN 166 i) i) (
    given (reads n (subN 166 j) j) (
    leN j (addN i 32))))))))

def LongestLaw : Prop :=
  allN (fun d => given (leN 72 d) (given (leN d 104) (
    reads (atRow 104) (subN 166 d) d)))

def EightLaw : Prop :=
  both (eqN (len samples) 8) (serves samples)

def CoverLaw : Prop :=
  allN (fun k =>
    iffP (someL (fun xs => both (serves xs) (leN (len xs) k))) (leN 8 k))

def ExplicitLaw : Prop :=
  allN (fun q =>
    iffP (countFrom q) (leN cutoff q))

def PriceLaw : Prop :=
  allN (fun k => allN (fun q => given (ends k) (
    iffP (forced q k) (leN cutoff q))))

def DifferentLaw : Prop :=
  allN (fun k => given (ends k) (
    negP (old (exception k))))

def NineteenLaw : Prop :=
  allN (fun k => allN (fun r => given (ends k) (
    iffP (reaches prior k r) (either (old r) (eqN r (exception k))))))

def EighteenLaw : Prop :=
  allN (fun k => allN (fun r => given (ends k) (
    iffP (reaches cutoff k r) (old r))))

theorem original_law : OriginalLaw := by
  intro h d cap
  obtain ⟨n,p,e⟩ := Window.Prefix.all_splits h d cap
  have u : d≤4200 := by change h+d≤166 at cap;omega
  exact ⟨n,(SplitTicket.same u).mpr ((SplitTicket.echo_iff u).mp ⟨p,e⟩)⟩

theorem prime_price_law : PrimePriceLaw := by
  intro q
  exact SplitTicket.price_at q

theorem seventeenth_law : SeventeenthLaw := by
  exact ⟨Window.Prefix.first_sixteen.1,Window.Prefix.first_sixteen.2.1⟩

theorem impossible_law : ImpossibleLaw := by
  exact Window.Prefix.impossible

theorem fixed_row_law : FixedRowLaw := by
  exact SplitTicket.one_sample

theorem budget_law : BudgetLaw := by
  exact SplitTicket.all_cost

theorem two_gaps_law : TwoGapsLaw := by
  exact SplitTicket.fails

theorem nearest_law : NearestLaw := by
  intro d h
  exact SplitTicket.quote_row h

theorem span_law : SpanLaw := by
  intro n i j a b e f
  exact SplitTicket.range_one a b e f

theorem longest_law : LongestLaw := by
  intro d a b
  exact SplitTicket.thirty_three a b

theorem eight_law : EightLaw := by
  exact ⟨rfl,SplitTicket.eight_work⟩

theorem cover_law : CoverLaw := by
  exact SplitTicket.cover_price

theorem explicit_law : ExplicitLaw := by
  intro q
  exact Window.Three.explicit_cutoff q

theorem price_law : PriceLaw := by
  intro k q h
  exact Window.Three.all_twelve h.1 h.2

theorem different_law : DifferentLaw := by
  intro k h
  exact (OneLast.range h.1 h.2).2.2

theorem nineteen_law : NineteenLaw := by
  intro k r h
  exact OneLast.before h.1 h.2 r

theorem eighteen_law : EighteenLaw := by
  intro k r h
  exact OneLast.after h.1 h.2 r

end LastPrime
