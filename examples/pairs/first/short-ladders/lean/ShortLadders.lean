import ByteWords
namespace ShortLadders
abbrev Batch := Finset ℕ
def allS (p : Batch → Prop) := ∀ s,p s
def belongs (x : Nat) (s : Batch) := x ∈ s
def size (s : Batch) := s.card
def allN (p : Nat → Prop) := ∀ x,p x
def someN (p : Nat → Prop) := ∃ x,p x
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def deny (p : Prop) := ¬p
def iffP (p q : Prop) := p ↔ q
def eqN (x y : Nat) := x=y
def leN (x y : Nat) := x≤y
def ltN (x y : Nat) := x<y
def addN (x y : Nat) := x+y
def subN (x y : Nat) := x-y
def mulN (x y : Nat) := x*y
def minN := Nat.min
def remN (x y : Nat) := x%y
def pow2 (j : Nat) := 2^j
def powN (x y : Nat) := x^y
def next (n : Nat) := n+1
def lg := Nat.log2
def dv (a b : Nat) := a ∣ b
def bin := Nat.choose
def ways := Window.K.ways
def hit := Window.Warning.Extra
def fee := Short.fee
def distinctLow := Short.Apart
def level := Six.level
def pop := Six.population
def popList := (List.range 7).map pop
def words := Six.bytes
def listed (a : Nat) := a ∈ words
def unique := words.Nodup
def lengthN := words.length
def ns := List.nil (α:=ℕ)
def put := List.cons (α:=ℕ)
def same (xs ys : List ℕ) := xs=ys

def ticket : Nat → Nat → Nat :=
  fun k w => addN (mulN (subN k 1) w) (fee k)

def start : Nat → Nat :=
  fun k => addN (mulN k (next (lg (subN k 1)))) (fee k)

def height : Nat → Nat → Nat :=
  fun k j => addN (start k) (mulN (subN k 1) (subN (pow2 j) 1))

def bill : Nat → Nat → Nat :=
  fun k j => addN (mulN k (start k)) (mulN (mulN k (subN k 1)) j)

def through : Nat → Nat → Batch → Prop :=
  fun k m s => allN (fun n => given (belongs n s) (both (leN n m) (hit n k)))

def sparse : Nat → Prop :=
  fun k => someN (fun a => someN (fun b => allN (fun m => allS (fun s =>
    given (through k m s) (leN (size s) (addN a (mulN b (lg (lg m)))))))))

def falls : Nat → Nat → Nat → Prop :=
  fun n k d => dv (pow2 d) (ways n k)

def series : Nat → Nat → Nat → Nat → Prop :=
  fun b d m a => someN (fun n => both (ltN b n) (both (eqN (remN n m) a) (falls n 18 d)))

def atMost : Nat → Nat → Nat → Prop :=
  fun b d c => allS (fun s => given
    (allN (fun a => given (belongs a s) (series b d 64 a))) (leN (size s) c))

def inside : Nat → Nat → Prop :=
  fun b d => allN (fun n => given (ltN b n) (given (falls n 18 d) (listed (remN n 256))))

def EventLaw : Prop :=
  allN (fun k => allN (fun n =>
    iffP (hit n k) (both (ltN k n) (someN (fun j => eqN (ways n k) (pow2 j))))))

def ThresholdLaw : Prop :=
  allN (fun k =>
    iffP (sparse k) (leN 2 k))

def BlocksLaw : Prop :=
  allN (fun n => allN (fun k => allN (fun a =>
    given (ltN 0 a) (given (leN (mulN k a) n) (
    leN (powN a k) (bin n k))))))

def WordsLaw : Prop :=
  allN (fun k => allN (fun w => given (leN 2 k) (
    allS (fun s => given (distinctLow w s) (given (allN (fun x => given (belongs x s) (falls x k (ticket k w)))) (
    leN (size s) k))))))

def BandLaw : Prop :=
  allN (fun k => allN (fun t => allN (fun h =>
    given (leN 2 k) (given (leN (addN (start k) (mulN (subN k 1) h)) t) (allS (fun s =>
    given (allN (fun n => given (belongs n s) (both (leN (pow2 t) n) (both (ltN n (pow2 (next (addN t h)))) (hit n k))))) (
    leN (size s) k)))))))

def ClimbLaw : Prop :=
  allN (fun k => allN (fun j => given (leN 2 k) (
    allS (fun s => given (allN (fun n => given (belongs n s) (both (ltN n (pow2 (height k j))) (hit n k)))) (
    leN (size s) (bill k j))))))

def CostLaw : Prop :=
  allN (fun k => allN (fun m => given (leN 2 k) (
    allS (fun s => given (through k m s) (
    leN (size s) (bill k (next (lg (lg m)))))))))

def NearbyLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun b =>
    given (ltN a 64) (given (leN d (level a)) (given (leN d 6) (
    series b d 64 a))))))

def ProfileLaw : Prop :=
  same popList (put 64 (put 48 (put 32 (put 24 (put 20 (put 18 (put 17 ns)))))))

def CeilingLaw : Prop :=
  allN (fun b => allN (fun d => allN (fun c =>
    iffP (atMost b d c) (leN (pop (minN d 6)) c))))

def FirstDepthLaw : Prop :=
  allN (fun b => allN (fun d =>
    iffP (atMost b d 18) (leN 5 d)))

def LossLaw : Prop :=
  allN (fun b => allN (fun d => given (leN 6 d) (
    both (atMost b d 17) (deny (atMost b d 16)))))

def LateLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun b =>
    given (ltN a 64) (given (leN 6 (level a)) (
    series b d 64 a)))))

def ByteListLaw : Prop :=
  both unique (both (eqN lengthN 18) (deny (listed 101)))

def ByteDepthLaw : Prop :=
  allN (fun d => allN (fun b =>
    iffP (inside b d) (leN 8 d)))

def ReturnLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun b =>
    given (listed a) (
    series b d 256 a))))

def ExtraLaw : Prop :=
  allN (fun b =>
    series b 7 256 101)

def PairLaw : Prop :=
  both (listed 37) (listed 165)

def TwinsLaw : Prop :=
  allN (fun x => allN (fun y => given (listed x) (
    given (listed y) (given (ltN x y) (given (eqN (remN x 64) (remN y 64)) (
    both (eqN x 37) (eqN y 165)))))))

def NecessaryLaw : Prop :=
  allN (fun n => given (hit n 18) (
    listed (remN n 256)))

theorem event_law : EventLaw := by
  intro k n
  exact Window.Warning.power_iff n k

theorem threshold_law : ThresholdLaw := by
  exact Short.sparse

theorem blocks_law : BlocksLaw := by
  exact Short.blocks

theorem words_law : WordsLaw := by
  exact Short.cap

theorem band_law : BandLaw := by
  intro k t h K W s
  exact Short.band K W s

theorem climb_law : ClimbLaw := by
  exact Short.envelope

theorem cost_law : CostLaw := by
  exact Short.universal

theorem nearby_law : NearbyLaw := by
  exact Six.late

theorem profile_law : ProfileLaw := by
  exact Six.counts

theorem ceiling_law : CeilingLaw := by
  exact Six.exact_any

theorem first_depth_law : FirstDepthLaw := by
  exact Six.threshold

theorem loss_law : LossLaw := by
  exact Six.loss

theorem late_law : LateLaw := by
  exact Six.forever

theorem byte_list_law : ByteListLaw := by
  exact Six.different

theorem byte_depth_law : ByteDepthLaw := by
  exact Six.all_in

theorem return_law : ReturnLaw := by
  exact Six.attainable

theorem extra_law : ExtraLaw := by
  exact Six.rejected

theorem pair_law : PairLaw := by
  exact Six.pair

theorem twins_law : TwinsLaw := by
  exact Six.twins

theorem necessary_law : NecessaryLaw := by
  exact Six.hit

end ShortLadders
