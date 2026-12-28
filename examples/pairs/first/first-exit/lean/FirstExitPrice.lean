import ExactCut
namespace FirstExitPrice
open Window.K Window.Warning Window.High
abbrev Whole := ℤ
def allN (p : Nat → Prop) := ∀ x,p x
def allI (p : Whole → Prop) := ∀ x,p x
def someN (p : Nat → Prop) := ∃ x,p x
def given (a b : Prop) := a → b
def deny (a : Prop) := ¬a
def iffP (a b : Prop) := a ↔ b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def eqN (a b : Nat) := a=b
def leN (a b : Nat) := a≤b
def ltN (a b : Nat) := a<b
def neN (a b : Nat) := a≠b
def mulN (a b : Nat) := a*b
def next (a : Nat) := a+1
def addN (a b : Nat) := a+b
def pow2 (a : Nat) := 2^a
def odd (a : Nat) := Odd a
def dv (a b : Nat) := a ∣ b
def half (a : Nat) := a/2
def count := Window.K.ways
def hit := Window.Warning.Extra
def common := Nat.lcmUpto
def eqI (a b : Whole) := a=b
def leI (a b : Whole) := a≤b
def ltI (a b : Whole) := a<b
def addI (a b : Whole) := a+b
def subI (a b : Whole) := a-b
def mulI (a b : Whole) := a*b
def modI (a b : Whole) := a%b
def dvI (a b : Whole) := a ∣ b
def up (x : Nat) := (x : Whole)
def bits := TwoSides.bits
def low := TwoSides.low
def high := TwoSides.high
def partner := TwoSides.partner
def shuts := TwoSides.shuts
def cap512 := TwoSides.cap512
def address := TwoSides.address
def follows := TwoSides.follows
def closeAt := TwoSides.closeAt
def capped (x : Whole) := TwoSides.capped x.toNat
def factor (x : Whole) := TwoSides.factor x.toNat
def zeros (x : Whole) (d : Nat) := TwoSides.zeros x.toNat d
def big := (765765:Whole)
def prev := (161793:Whole)
def nextRow := (1210369:Whole)
def largeStep := (2097152:Whole)
def absurdity := False

def middle : Nat → Nat :=
  fun k => addN (mulN 2 k) 1

def paid : Nat → Nat → Prop :=
  fun k n => both (hit n k) (neN n (middle k))

def tight : Nat → Nat → Prop :=
  fun k n => dv (next n) (half (common k))

def lowPass : Nat → Prop :=
  fun d => allI (fun x => given (factor x) (deny (zeros x d)))

def highPass : Nat → Prop :=
  fun d => allI (fun x => given (capped x) (deny (zeros x d)))

def floor : Nat → Nat → Whole → Whole → Whole :=
  fun b s m a => mulI a (partner b s m a)

def after : Nat → Nat → Whole → Whole → Prop :=
  fun b s a t => both (leN s b) (both (both (leI (up 0) a) (ltI a (bits s)))
    (both (leI (up 0) t) (dvI (bits s) (subI t a))))

def total : Whole :=
  mulI (up 2) cap512

def panel : Nat → Nat → Prop :=
  fun n x => both (odd x) (both (eqN (next n) (mulN 512 x))
    (dvI (bits 764) (up (count n 1023))))

def EventLaw : Prop :=
  allN (fun k => allN (fun n =>
    iffP (hit n k) (both (ltN k n) (someN (fun j => eqN (count n k) (pow2 j))))))

def TwiceLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 5 k) (
    given (odd k) (given (paid k n) (
    dv (next n) (mulN (common k) 2))))))

def TopLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 5 k) (
    given (leN k 1023) (given (odd k) (given (paid k n) (
    tight k n))))))

def SearchLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 5 k) (
    given (leN k 1023) (given (odd k) (
    iffP (hit n k) (either (eqN n (middle k))
      (both (ltN (middle k) n) (both (tight k n)
        (someN (fun j => eqN (count n k) (pow2 j)))))))))))

def CutoffLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 5 k) (
    given (odd k) (given (paid k n) (given (deny (tight k n)) (
    leN 1025 k))))))

def PinchLaw : Prop :=
  allN (fun b => allN (fun s => allI (fun m =>
    allI (fun a => allI (fun t => allI (fun y =>
    given (after b s a t) (given (leI (up 0) y) (given (eqI m (mulI (addI (up 1) (mulI (bits b) t)) y)) (
    leI (floor b s m a) (high (addN b b) m))))))))))

def HeadLaw : Prop :=
  allN (fun b => allI (fun m => allI (fun z =>
    allI (fun y => given (ltI (up 0) z) (given (leI (up 0) y) (
    given (eqI m (mulI (addI (up 3) (mulI (bits b) z)) y)) (
    leI (low b m) (mulI (up 3) (high b m)))))))))

def GrowthLaw : Prop :=
  allN (fun b => allN (fun s => allN (fun u =>
    allI (fun m => allI (fun t => given (leN s u) (
    given (shuts b s m t) (
    shuts b u m t)))))))

def TinyLaw : Prop :=
  allN (fun s =>
    iffP (shuts 3 s (up 117) (up 3)) (leN 2 s))

def PinTwelveLaw : Prop :=
  allI (fun x => given (capped x) (given (zeros x 12) (
    eqI (modI x (up 256)) (up 1))))

def PinHighLaw : Prop :=
  allI (fun x => given (ltI (up 1) x) (given (eqI (modI x (up 2)) (up 1)) (
    given (zeros x 25) (
    eqI (modI x largeStep) nextRow))))

def SevenLaw : Prop :=
  allI (fun x => allI (fun y => given (ltI (up 1) x) (
    given (eqI (mulI x y) big) (given (eqI (modI x (up 256)) (up 1)) (
    absurdity)))))

def PricesLaw : Prop :=
  allN (fun d =>
    both (iffP (lowPass d) (leN 12 d)) (iffP (highPass d) (leN 25 d)))

def ControlsLaw : Prop :=
  both (both (factor (up 385)) (zeros (up 385) 11))
    (both (both (capped prev) (zeros prev 24)) (zeros nextRow 25))

def MultipleLaw : Prop :=
  eqI (mulI (up 512) cap512) (up (common 1023))

def StopsLaw : Prop :=
  both (deny (closeAt 252 address)) (closeAt 253 address)

def FinalPriceLaw : Prop :=
  allI (fun t => given (dvI (bits 253) (subI t address)) (allN (fun s =>
    iffP (closeAt s t) (leN 253 s))))

def AddressLaw : Prop :=
  allN (fun n => allN (fun x => given (panel n x) (
    follows (up x))))

def ImpossibleLaw : Prop :=
  allI (fun x => given (follows x) (
    deny (dvI x total)))

theorem event_law : EventLaw := by
  intro k n
  exact power_iff n k

theorem twice_law : TwiceLaw := by
  intro k n h o u
  exact Window.Block.even_divisor h o u.1 u.2

theorem top_law : TopLaw := by
  intro k n h l o u
  exact Window.High.drop_top h l o u.1 u.2

theorem search_law : SearchLaw := by
  intro k n h l o
  constructor
  · intro p
    rcases eq_or_lt_of_le (lower_half n k p) with e|e
    · exact .inl e.symm
    exact .inr ⟨e,drop_top h l o p e.ne',(power_iff _ _).mp p |>.2⟩
  · rintro (rfl | ⟨e,_,v⟩)
    · exact halfway k
    exact (power_iff _ _).mpr ⟨by unfold ltN middle addN mulN at e;omega,v⟩

theorem cutoff_law : CutoffLaw := by
  intro k n h o a b
  exact (Window.High.first_outside h o (n:=n) ⟨a.1,a.2,b⟩).1

theorem pinch_law : PinchLaw := by
  intro b s m a t y h p eq
  exact TwoSides.pinch (b:=b) (s:=s) (a:=a) (t:=t) (y:=y) h.1 h.2.1 h.2.2.1 p h.2.2.2 eq

theorem head_law : HeadLaw := by
  intro b m z y zp yp eq
  exact TwoSides.head_bound (b:=b) (z:=z) (y:=y) zp yp eq

theorem growth_law : GrowthLaw := by
  intro b s u m t h p
  exact TwoSides.persistent h p

theorem tiny_law : TinyLaw := by
  exact TwoSides.tiny

theorem pin_twelve_law : PinTwelveLaw := by
  intro x cap v
  have l := cap.1
  change 1 < x.toNat at l
  have e := TwoSides.pin12 cap.2.1 v
  have a := congrArg (Nat.cast : ℕ → ℤ) e
  rw [Int.natCast_emod,Int.toNat_of_nonneg (by omega)] at a
  exact a

theorem pin_high_law : PinHighLaw := by
  intro x h odd v
  change (1:ℤ)<x at h
  change x%2=(1:ℤ) at odd
  have ox : Odd x.toNat := Nat.odd_iff.mpr (by
    have eq : (x.toNat:ℤ) % 2 = 1 := by rwa [Int.toNat_of_nonneg (by omega)]
    exact_mod_cast eq)
  have a := congrArg (Nat.cast : ℕ → ℤ) (TwoSides.pin25 ox v)
  rw [Int.natCast_emod,Int.toNat_of_nonneg (by omega)] at a
  exact a

theorem seven_law : SevenLaw := by
  intro x y a prod r
  change (1:ℤ)<x at a
  change x*y=765765 at prod
  change x%256=1 at r
  have p : 0<y := by nlinarith
  have X : (x.toNat:ℤ)=x := Int.toNat_of_nonneg (by omega)
  have Y : (y.toNat:ℤ)=y := Int.toNat_of_nonneg p.le
  have e : (x.toNat:ℤ)*(y.toNat:ℤ)=765765 := by rwa [X,Y]
  exact TwoSides.seven x.toNat y.toNat (by omega) (by exact_mod_cast e) (by
    have v : (x.toNat:ℤ)%256 = 1 := by rwa [X]
    exact_mod_cast v)

theorem prices_law : PricesLaw := by
  intro d
  constructor
  · refine ⟨fun p => (TwoSides.factor_price d).mp ?_,fun h x => (TwoSides.factor_price d).mpr h x.toNat⟩
    intro x
    simpa [factor,zeros,given,deny] using p (x:ℤ)
  · refine ⟨fun p => (TwoSides.size_price d).mp ?_,fun h x => (TwoSides.size_price d).mpr h x.toNat⟩
    intro x
    simpa [capped,zeros,given,deny] using p (x:ℤ)

theorem controls_law : ControlsLaw := by
  exact ⟨⟨⟨by decide,by decide⟩,TwoSides.last_factor⟩,
    ⟨⟨by decide,by decide,by decide⟩,TwoSides.last_cap⟩,TwoSides.witness_cap⟩

theorem multiple_law : MultipleLaw := by
  exact TwoSides.cap_exact

theorem stops_law : StopsLaw := by
  exact ⟨TwoSides.last_low,TwoSides.stop_now⟩

theorem final_price_law : FinalPriceLaw := by
  exact TwoSides.stop_price

theorem address_law : AddressLaw := by
  intro n x h
  have a := h.2.1
  change n+1=512*x at a
  have v := h.2.2
  change (2:ℤ)^764 ∣ (Window.K.ways n 1023:ℤ) at v
  have w : (2:ℕ)^764 ∣ Window.K.ways n 1023 := by exact_mod_cast v
  rw [show n=512*x-1 by omega] at w
  exact TwoSides.receive x h.1 w

theorem impossible_law : ImpossibleLaw := by
  intro x h
  exact TwoSides.rejects h

end FirstExitPrice
