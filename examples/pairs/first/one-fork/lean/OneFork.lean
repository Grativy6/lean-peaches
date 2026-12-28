import PriceFork
noncomputable section
namespace OneFork
open Stripes Stripes.Density Stripes.View Window.Settling
def allN (p : Nat → Prop) := ∀ x,p x
def someN (p : Nat → Prop) := ∃ x,p x
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def iffP (p q : Prop) := p ↔ q
def eqN (x y : Nat) := x=y
def ltN (x y : Nat) := x<y
def leN (x y : Nat) := x≤y
def remN (x y : Nat) := x%y
def addN (x y : Nat) := x+y
def subN (x y : Nat) := x-y
def mulN (x y : Nat) := x*y
def divN (x y : Nat) := x/y
def bits (n : Nat) := 2^n
def inClass (k : Nat) := k%2^46=B
def lower (k : Nat) := k%2^47=B
def indexParent (k s : Nat) := symbol k A 47=s
def indexLeft (k s : Nat) := symbol k A 48=s
def noLoss (k : Nat) := loss (cleared k) A 47=0
def input := ForkRead.input
def degrees (k p l r : Nat) := size k A 47=p ∧ size k A 48=l ∧ size k R 48=r
def decode := ForkRead.decode
def populated (t j : Nat) := ForkRead.occupied t j
def twoCounts (t l r : Nat) :=
  roots (input t) A 48=l ∧ roots (input t) R 48=r

def total : Nat → Nat :=
  fun t => addN (divN (addN t 1) 2) 1

def west : Nat → Nat :=
  fun t => addN (divN (addN t 3) 4) (subN 1 (remN t 2))

def east : Nat → Nat :=
  fun t => addN (divN (addN t 1) 4) (remN t 2)

def sameBag : Nat → Nat → Prop :=
  fun t u => either
    (both (eqN (west t) (west u)) (eqN (east t) (east u)))
    (both (eqN (west t) (east u)) (eqN (east t) (west u)))

def slot : Nat → Nat → Prop :=
  fun t j => either (eqN j t) (ltN (mulN 2 j) t)

def separates : Nat → Nat → Prop :=
  fun t m => allN (fun i => allN (fun j =>
    given (slot t i) (given (slot t j)
    (given (eqN (remN i m) (remN j m)) (eqN i j)))))

def enough : Nat → Nat → Prop :=
  fun t w => allN (fun i => allN (fun j =>
    given (populated t i) (given (populated t j)
    (given (eqN (remN i (bits w)) (remN j (bits w))) (eqN i j)))))

def OriginalLaw : Prop :=
  allN (fun k => given (inClass k) (
    both (indexParent k 2) (both (noLoss k) (iffP (indexLeft k 2) (lower k)))))

def InputsLaw : Prop :=
  allN (fun k =>
    iffP (inClass k) (someN (fun t => eqN k (input t))))

def ReportLaw : Prop :=
  allN (fun t =>
    degrees (input t) (total t) (west t) (east t))

def ForcedLaw : Prop :=
  allN (fun t => allN (fun p => allN (fun l =>
    allN (fun r => given (degrees (input t) p l r) (
    both (eqN p (total t)) (both (eqN l (west t)) (eqN r (east t))))))))

def BalanceLaw : Prop :=
  allN (fun t =>
    eqN (addN (west t) (east t)) (total t))

def FlagLaw : Prop :=
  allN (fun t =>
    iffP (ltN (east t) (west t)) (eqN (remN t 2) 0))

def TieLaw : Prop :=
  allN (fun t =>
    iffP (eqN (west t) (east t)) (eqN (remN t 4) 1))

def OrderedLaw : Prop :=
  allN (fun t =>
    eqN (decode (west t) (east t)) t)

def ReturnLaw : Prop :=
  allN (fun k => allN (fun p => allN (fun l =>
    allN (fun r => given (inClass k) (given (degrees k p l r) (
    eqN (input (decode l r)) k))))))

def ParentLaw : Prop :=
  allN (fun t => allN (fun u => given (ltN t u) (
    iffP (eqN (total t) (total u)) (both (eqN (remN t 2) 1) (eqN u (addN t 1))))))

def OneBitLaw : Prop :=
  allN (fun w =>
    iffP (allN (fun i => allN (fun j => given (eqN (total i) (total j))
      (given (eqN (remN i (bits w)) (remN j (bits w))) (eqN i j))))) (leN 1 w))

def SortedLaw : Prop :=
  allN (fun t => allN (fun u => given (ltN t u) (
    iffP (sameBag t u) (both (eqN (remN t 4) 3) (eqN u (addN t 1))))))

def RootsLaw : Prop :=
  allN (fun t => allN (fun l => allN (fun r =>
    given (ltN t 8) (
    iffP (twoCounts t l r) (both (eqN l (west t)) (eqN r (east t)))))))

def SwappedLaw : Prop :=
  allN (fun t => allN (fun u => given (ltN t u) (
    given (ltN u 8) (
    iffP (both (eqN (west t) (east u)) (eqN (east t) (west u))) (both (eqN t 3) (eqN u 4))))))

def RosterLaw : Prop :=
  allN (fun t => allN (fun j => given (ltN t 8) (
    iffP (populated t j) (slot t j))))

def RemainderLaw : Prop :=
  allN (fun t => allN (fun m => given (ltN 0 m) (
    iffP (separates t m) (ltN t m))))

def MinimumLaw : Prop :=
  allN (fun t => allN (fun w => given (ltN t 8) (
    iffP (enough t w) (ltN t (bits w)))))

theorem original_law : OriginalLaw := by
  intro k h
  exact Stripes.View.same_parent h

theorem inputs_law : InputsLaw := by
  intro k
  constructor
  · intro h
    refine ⟨k/2^46,?_⟩
    unfold eqN input ForkRead.input
    change k%2^46=B at h
    rw [←h,Nat.mod_add_div]
  · rintro ⟨t,e⟩
    exact (show k=ForkRead.input t from e).symm ▸ ForkRead.class_of t

theorem report_law : ReportLaw := by
  exact ForkRead.numbers

theorem forced_law : ForcedLaw := by
  intro t p l r h
  obtain ⟨a,b,c⟩ := h
  obtain ⟨x,y,z⟩ := ForkRead.numbers t
  exact ⟨a.symm.trans x,b.symm.trans y,c.symm.trans z⟩

theorem balance_law : BalanceLaw := by
  intro t
  obtain ⟨p,l,r⟩ := ForkRead.numbers t
  exact (congrArg₂ Nat.add l.symm r.symm).trans ((ForkRead.conserve t).symm.trans p)

theorem flag_law : FlagLaw := by
  intro t
  have h := ForkRead.turn t
  rw [(ForkRead.numbers t).2.1,(ForkRead.numbers t).2.2] at h
  exact h

theorem tie_law : TieLaw := by
  intro t
  have h := ForkRead.tie_iff t
  rw [ForkRead.tie,(ForkRead.numbers t).2.1,(ForkRead.numbers t).2.2] at h
  exact h

theorem ordered_law : OrderedLaw := by
  intro t
  have h := ForkRead.ordered t
  rw [(ForkRead.numbers t).2.1,(ForkRead.numbers t).2.2] at h
  exact h

theorem return_law : ReturnLaw := by
  intro k p l r C D
  obtain ⟨_,a,b⟩ := D
  unfold eqN
  rw [←a,←b]
  exact ForkRead.named k C

theorem parent_law : ParentLaw := by
  intro t u lt
  have h := ForkRead.parent_pair t u lt
  rw [(ForkRead.numbers t).1,(ForkRead.numbers u).1] at h
  exact h

theorem one_bit_law : OneBitLaw := by
  intro w
  have h := ForkRead.price w
  simp only [(ForkRead.numbers _).1] at h
  exact h

theorem sorted_law : SortedLaw := by
  intro t u lt
  have h := ForkRead.exchange t u lt
  rw [(ForkRead.numbers t).2.1,(ForkRead.numbers t).2.2,
    (ForkRead.numbers u).2.1,(ForkRead.numbers u).2.2] at h
  exact h

theorem roots_law : RootsLaw := by
  intro t l r T
  obtain ⟨a,b⟩ := ForkRead.observed t T
  exact ⟨fun ⟨u,v⟩ => ⟨u.symm.trans a,v.symm.trans b⟩,
    fun ⟨u,v⟩ => ⟨a.trans u.symm,b.trans v.symm⟩⟩

theorem swapped_law : SwappedLaw := by
  intro t u lt h
  have p := ForkRead.threshold t u lt h
  obtain ⟨a,b⟩ := ForkRead.observed t (lt_of_lt_of_le lt (Nat.le_of_lt h))
  obtain ⟨c,d⟩ := ForkRead.observed u h
  rw [a,b,c,d] at p
  exact p

theorem roster_law : RosterLaw := by
  exact ForkRead.roster

theorem remainder_law : RemainderLaw := by
  exact ForkRead.width_rule

theorem minimum_law : MinimumLaw := by
  exact ForkRead.exact_price

end OneFork
