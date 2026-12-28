import OfferSheet
import Needle
open Window.K Window.Slots Window.Warning
noncomputable section

namespace FewerZeros

def eqN (a b : Nat) := a = b
def neN (a b : Nat) := a ≠ b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def plusN (a b : Nat) := a+b
def timesN (a b : Nat) := a*b
def warned := Extra
def full (n k : Nat) := k<n ∧ ∃ j : Nat, ways n k=2^j
def hit := Extra
def first := Window.Witness.strong
def eligible := ShortRate.qualifies
def sameClass (x y : Nat) := x%16=y%16
def byCount := Between
def combined (b : Nat) :=
  let s := rowsOf 16 ∪ {n | ShortRate.rejected n}
  s.Finite ∧ 1≤s.ncard ∧ s.ncard≤b
def rate := ShortRate.uniformRate
def discounted := ShortRate.need
def names := Endings.separatesByte
def contains := Endings.keeps
def reads (m x y : Nat) := m &&& (x%256) = m &&& (y%256)
def inputs16 :=
  (∀ x d : Nat, 16<x → x.log2<ShortRate.base → 2^d∣ways x 16 →
    d≤x.log2+27 ∧ (x≠33 → d≤x.log2+18)) ∧
  (∀ x y : Nat, 16<x → x<y → ShortRate.base≤x.log2 → ∀ m d H r : Nat,
    ShortRate.method m d H r → Engine.Evaluation 16 x y m d H r)
def inputs18 :=
  (∀ n : Nat, n.log2<262146 → Extra n 18 → n=37) ∧ Engine.Offers 18 90483 9219679
def inputs20 :=
  (∀ n : Nat, n.log2<262146 → Extra n 20 → n=41) ∧ Engine.Offers 20 111455 12610807
def tenth (u : Nat) := u/10

def WarningLaw : Prop :=
allN (fun n => allN (fun k => iffP (warned n k) (full n k)))

def ListLaw : Prop :=
implies inputs16 (implies inputs18 (implies inputs20
  (both (byCount 16 17) (both (byCount 18 19) (byCount 20 21)))))

def OriginalLaw : Prop :=
implies inputs16 (allN (fun x => allN (fun y => implies (first x)
  (implies (negP (hit x 16)) (implies (sameClass x y) (iffP (hit y 16) (eqN y 33)))))))

def MoreLaw : Prop :=
allN (fun x => implies (first x) (eligible x))

def CatchLaw : Prop :=
implies inputs16 (allN (fun x => implies (hit x 16) (implies (neN x 33) (eligible x))))

def SingleLaw : Prop :=
implies inputs16 (allN (fun x => allN (fun y => implies (eligible x)
  (implies (eligible y) (implies (sameClass x y) (eqN x y))))))

def ShutLaw : Prop :=
implies inputs16 (allN (fun x => allN (fun y => implies (eligible x)
  (implies (negP (hit x 16)) (implies (sameClass x y) (iffP (hit y 16) (eqN y 33)))))))

def TogetherLaw : Prop :=
implies inputs16 (combined 17)

def PriceLaw : Prop :=
allN (fun c => iffP (rate c) (leN 990 c))

def SavingLaw : Prop :=
allN (fun u => eqN (plusN (discounted u) (tenth u)) (timesN 10 u))

def EighteenLaw : Prop :=
allN (fun m => implies (ltN m 256) (iffP (names 18 m) (contains m 143)))

def TwentyLaw : Prop :=
allN (fun m => implies (ltN m 256) (iffP (names 20 m) (contains m 175)))

def ReadEighteenLaw : Prop :=
implies inputs18 (allN (fun x => allN (fun y => implies (hit x 18) (implies (hit y 18)
  (implies (neN x 37) (implies (neN y 37) (implies (reads 143 x y) (eqN x y))))))))

def ReadTwentyLaw : Prop :=
implies inputs20 (allN (fun x => allN (fun y => implies (hit x 20) (implies (hit y 20)
  (implies (neN x 41) (implies (neN y 41) (implies (reads 175 x y) (eqN x y))))))))

theorem warning_law : WarningLaw := by
  exact Window.Warning.power_iff

theorem list_law : ListLaw := by
  intro _ _ _
  exact Window.Slots.three_lists

theorem original_law : OriginalLaw := by
  intro _ x y test no same
  exact Window.Witness.shuts test no y same

theorem more_law : MoreLaw := by
  intro _ test
  exact ShortRate.contains test

theorem catch_law : CatchLaw := by
  intro _ _ yes other
  exact ShortRate.other_qualifies yes other

theorem single_law : SingleLaw := by
  intro _ _ _ hx hy same
  exact ShortRate.unique hx hy same

theorem shut_law : ShutLaw := by
  intro _ _ _ test no same
  exact ShortRate.closes test no same

theorem together_law : TogetherLaw := by
  intro _
  obtain ⟨fh,fn,cap⟩ := ShortRate.remaining
  refine ⟨fh.union fn,?_,(Set.ncard_union_le _ _).trans cap⟩
  exact Window.Slots.three_lists.1.2.1.trans
    (Set.ncard_le_ncard Set.subset_union_left (fh.union fn))

theorem price_law : PriceLaw := by
  exact ShortRate.sharp

theorem saving_law : SavingLaw := by
  intro u
  unfold eqN plusN discounted ShortRate.need timesN tenth
  omega

theorem eighteen_law : EighteenLaw := by
  intro m bound
  exact Endings.mask18 bound

theorem twenty_law : TwentyLaw := by
  intro m bound
  exact Endings.mask20 bound

theorem read_eighteen_law : ReadEighteenLaw := by
  intro _ x y hx hy dx dy same
  have ok := (Endings.mask18 (by decide : 143<256)).mpr (by decide)
  exact Endings.identify ok Window.Slots.low_eight18 hx hy dx dy same

theorem read_twenty_law : ReadTwentyLaw := by
  intro _ x y hx hy dx dy same
  have ok := (Endings.mask20 (by decide : 175<256)).mpr (by decide)
  exact Endings.identify ok Window.Slots.low_eight20 hx hy dx dy same

end FewerZeros
