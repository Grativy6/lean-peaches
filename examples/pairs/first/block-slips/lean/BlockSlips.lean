import Words
noncomputable section
namespace BlockSlips

abbrev Word := Slips.Word
def allN (f : Nat → Prop) := ∀ i,f i
def allWords (f : Word → Prop) := ∀ x,f x
def both (p q : Prop) := p ∧ q
def given (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def eqN (a b : Nat) := a=b
def ltN (a b : Nat) := a<b
def leN (a b : Nat) := a≤b
def plus (a b : Nat) := a+b
def sub (a b : Nat) := a-b
def mul (a b : Nat) := a*b
def half (a : Nat) := a/2
def remN (a b : Nat) := a%b
def low := Slips.RealStart.lo
def high := Slips.RealStart.hi
def accepts := Window.BlockPrice.accepts
def known := Window.BlockPrice.OnPlans accepts 17
def whole := Window.BlockPrice.Names accepts
def phase (i j : Nat) := Slips.RealStart.shift (i+17*j)
def offset := Slips.RealStart.offset
def physical := Slips.RealStart.physical
def early := Slips.early
def narrow := Slips.narrow
def work := Slips.works
def possible := Slips.possible
def twoPass := Slips.RealStart.two_pass
def small := Slips.small
def sameSlot := Slips.same_slot
def original := Slips.Words.original
def cost := Slips.cost
def limited := Slips.limited
def ends := Slips.front
def tail := Slips.tail
def budget := Slips.Budget.budget
def make := Slips.Budget.assign
def unpack := Slips.Words.unpack
def pow2 (b : Nat) := 2^b
def divN (a b : Nat) := a/b

def space : Nat → Nat → Nat :=
  fun s k => sub 17 (mul k (sub s 17))

def bill : Nat → Nat :=
  fun s => plus (plus (plus (plus 17 (space s 2)) (space s 4)) (space s 6)) (space s 8)

def extra : Nat → Nat :=
  fun p => plus p (half (plus p 1))

def few : Nat → Nat → Prop :=
  fun q r => both (ltN r q) (leN (mul 2 (sub q r)) r)

def usable : Nat → Prop :=
  fun e => both (leN 2 e) (leN e 9)

def StartLaw : Prop :=
  allN (fun x => iffP (accepts x) (both (leN low x) (leN x high)))

def GridLaw : Prop :=
  allN (fun i => allN (fun j => given (ltN i 17) (given (ltN j 17)
    (both (accepts (phase i j)) (both (eqN (remN (offset (phase i j)) 17) i)
    (eqN (divN (offset (phase i j)) 17) j))))))

def LabelsLaw : Prop :=
  allN (fun m => both (iffP (known m) (leN 17 m)) (iffP (whole m) (leN 289 m)))

def BitsLaw : Prop :=
  allN (fun b => both (iffP (known (pow2 b)) (leN 5 b)) (iffP (whole (pow2 b)) (leN 9 b)))

def TranslationLaw : Prop :=
  allN (fun s => allN (fun r => allWords (fun f => allWords (fun g =>
    iffP (physical s r f g) (work 289 17 s r f g)))))

def SpanLaw : Prop :=
  allN (fun n => allN (fun q => allWords (fun f => iffP (early n q f) (narrow n q f))))

def PairLaw : Prop :=
  allN (fun n => allN (fun q => allN (fun p => allN (fun r => given (ltN 0 q)
    (iffP (possible n q p r) (both (leN n (mul p q)) (leN n (mul p r))))))))

def PrefixLaw : Prop :=
  allN (fun a => allN (fun b =>
    iffP (twoPass a b) (both (leN 5 a) (leN 9 (plus a b)))))

def OriginalLaw : Prop :=
  allN (fun r => iffP (original r) (leN 17 r))

def RigidLaw : Prop :=
  allN (fun p => allN (fun q => allWords (fun f => given (ltN 0 q)
    (given (small (mul p q) p f) (given (early (mul p q) q f) (sameSlot p q f))))))

def EditsLaw : Prop :=
  allN (fun p => allN (fun q => allN (fun s => allN (fun r =>
    allWords (fun f => allWords (fun g => given (work (mul p q) q s r f g)
      (leN (mul p (sub q r)) (cost p q f))))))))

def SparesLaw : Prop :=
  allN (fun p => allN (fun q => allN (fun s => allN (fun r =>
    given (few q r) (iffP (limited p q s r) (leN (extra p) s))))))

def EndsLaw : Prop :=
  allN (fun p => allN (fun q => allN (fun r => given (few q r)
    (both (work (mul p q) q (extra p) r (ends p q r) (tail r))
          (eqN (cost p q (ends p q r)) (mul p (sub q r)))))))

def MinimumLaw : Prop :=
  allN (fun s => iffP (possible 289 17 s 16) (leN 19 s))

def TradeLaw : Prop :=
  allN (fun s => allN (fun m =>
    iffP (budget s m) (both (leN 19 s) (leN (bill s) m))))

def BuildLaw : Prop :=
  allN (fun e => given (usable e)
    (both (physical (plus 17 e) 16 (make e) (tail 16))
      (eqN (cost 17 17 (make e)) (bill (plus 17 e)))))

def ReadLaw : Prop :=
  allN (fun e => given (usable e)
    (both (both (eqN (make e 144) 8) (eqN (make e 145) 8))
      (allN (fun x => given (ltN x 289)
        (eqN (unpack e (make e x) (remN x 16)) x)))))

def PricesLaw : Prop :=
  both (eqN (bill 19) 45) (both (eqN (bill 20) 33) (both (eqN (bill 21) 27)
    (both (eqN (bill 22) 24) (both (eqN (bill 23) 22) (both (eqN (bill 24) 20)
      (both (eqN (bill 25) 18) (eqN (bill 26) 17)))))))

theorem start_law : StartLaw := by
  exact Window.BlockPrice.where_start

theorem grid_law : GridLaw := by
  exact fun _ _ => Slips.RealStart.coordinate

theorem labels_law : LabelsLaw := by
  exact Window.BlockPrice.seventeen_or_289

theorem bits_law : BitsLaw := by
  exact Window.BlockPrice.bits

theorem translation_law : TranslationLaw := by
  exact Slips.RealStart.translate

theorem span_law : SpanLaw := by
  exact Slips.early_iff

theorem pair_law : PairLaw := by
  exact Slips.together

theorem prefix_law : PrefixLaw := by
  exact Slips.RealStart.price

theorem original_law : OriginalLaw := by
  exact Slips.Words.old_price

theorem rigid_law : RigidLaw := by
  exact fun _ _ _ => Slips.forced

theorem edits_law : EditsLaw := by
  exact fun _ _ _ _ _ _ => Slips.edits

theorem spares_law : SparesLaw := by
  exact fun p q s r H => Slips.trade p q s r H.1 H.2

theorem ends_law : EndsLaw := by
  exact fun p _ _ H => ⟨Slips.ready p H.1 H.2, Slips.attained p H.1 H.2⟩

theorem minimum_law : MinimumLaw := by
  exact Slips.Words.cheap

theorem trade_law : TradeLaw := by
  exact Slips.Budget.optimum

theorem build_law : BuildLaw := by
  exact Slips.Words.explicit

theorem read_law : ReadLaw := by
  exact Slips.Words.exact

theorem prices_law : PricesLaw := by
  unfold PricesLaw both eqN
  decide

end BlockSlips
