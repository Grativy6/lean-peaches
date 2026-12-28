import PanelInputs
open Window.Warning Window.FactorGap Window.Beyond Filter
noncomputable section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

namespace LongerView

def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def nextN (a : Nat) := a+1
def data := Earlier.Counts
def lastBound := Earlier.HighCost
def hits := Extra
def extra := Earlier.Other
def halfwayRow (k n : Nat) := n=2*k+1
def legacy (k n : Nat) := n=2*k+1 ∨ 3*(k+1)<n ∧ k^2<2^46*n
def wide (k n : Nat) := 2^511≤n ∨ 2^279≤k
def inside (k n : Nat) := 3*(k+1)<n ∧ k^2<Earlier.broad*n
def below (k n c : Nat) := k^2<c*n
def localTest (k n : Nat) := 2^511≤n ∨ Earlier.ticket Earlier.broad 512≤k
def first := Earlier.uniform
def second := Earlier.uniformAgain
def transfers := Earlier.sufficient
def buys (c h k : Nat) := Earlier.ticket c h≤k
def enough (c h k : Nat) := c*Earlier.edge h≤k^2
def entered (t k : Nat) := Earlier.start t≤k
def rangeBound (t k n : Nat) := n≤t*k^2
def earlier (t : Nat) := Earlier.start t ≤ 2^(height (t+1)/2+4) ∧ Earlier.start t<threshold (t+1)
def eventual (t : Nat) := ∀ᶠ k : Nat in atTop, ∀ n≤t*k^2, (Extra n k ↔ n=2*k+1)
def boxed (t k n : Nat) := k<Earlier.start t ∧ n≤t*(Earlier.start t-1)^2

def GapLaw : Prop :=
implies data (allN (fun k => allN (fun n =>
  implies (ltN 0 k) (implies (hits n k) (legacy k n)))))

def LongLaw : Prop :=
implies data (allN (fun k => allN (fun n =>
  implies (extra k n) (implies (wide k n) (below k n 256)))))

def ShortLaw : Prop :=
implies data (allN (fun k => allN (fun n =>
  implies (extra k n) (inside k n))))

def MovingLaw : Prop :=
implies data (allN (fun k => allN (fun n =>
  implies (extra k n) (implies (localTest k n) (below k n 144)))))

def FirstLaw : Prop :=
allN (fun c => iffP (first c) (leN 241 c))

def SecondLaw : Prop :=
allN (fun c => iffP (second c) (leN 144 c))

def LengthLaw : Prop :=
allN (fun c => allN (fun h => allN (fun k => implies (ltN 0 c)
  (implies (leN 2 h) (iffP (transfers c h k) (buys c h k))))))

def EdgeLaw : Prop :=
allN (fun c => allN (fun h => allN (fun k => implies (ltN 0 c)
  (implies (leN 2 h) (iffP (buys c h k) (enough c h k))))))

def PencilLaw : Prop :=
both (negP (buys 144 15 1535)) (buys 144 15 1536)

def EarlierLaw : Prop :=
allN (fun t => earlier t)

def OriginalLaw : Prop :=
implies data (implies lastBound (allN (fun t => eventual t)))

def ReadyLaw : Prop :=
implies data (implies lastBound (allN (fun t => allN (fun k => allN (fun n =>
   implies (entered t k) (implies (rangeBound t k n) (iffP (hits n k) (halfwayRow k n))))))))

def ConfinedLaw : Prop :=
implies data (implies lastBound (allN (fun t => allN (fun k => allN (fun n =>
   implies (hits n k) (implies (negP (halfwayRow k n)) (implies (rangeBound t k n) (boxed t k n))))))))

theorem gap_law : GapLaw := by
  intro _ k n pos h
  exact Window.FactorGap.alternative pos h

theorem long_law : LongLaw := by
  intro _ k n more big
  rcases big with long|wide
  · exact Window.FactorGap.later_long more.1 more.2.1 more.2.2 long
  · exact Window.FactorGap.later_wide wide more.2.1 more.2.2

theorem short_law : ShortLaw := by
  intro _ k n more
  exact Earlier.earlier more.1 more.2.1 more.2.2

theorem moving_law : MovingLaw := by
  intro _ k n more big
  exact Earlier.new_gate more.1 more.2.1 more.2.2 big

theorem first_law : FirstLaw := by
  exact Earlier.sharp

theorem second_law : SecondLaw := by
  exact Earlier.exactAgain

theorem length_law : LengthLaw := by
  intro c h k pos hi
  exact Earlier.exactly hi pos k

theorem edge_law : EdgeLaw := by
  intro c h k pos hi
  exact Earlier.exact_ticket hi pos k

theorem pencil_law : PencilLaw := by
  constructor
  · intro h
    have := (Earlier.exact_ticket (by decide : 2≤15) (by decide : 0<144) 1535).mp h
    exact (by decide : ¬144*Earlier.edge 15≤1535^2) this
  · exact (Earlier.exact_ticket (by decide : 2≤15) (by decide : 0<144) 1536).mpr (by decide)

theorem earlier_law : EarlierLaw := by
  exact Earlier.smaller_start

theorem original_law : OriginalLaw := by
  intro _ _
  exact Window.Beyond.beyond

theorem ready_law : ReadyLaw := by
  intro _ _
  exact Earlier.ready

theorem confined_law : ConfinedLaw := by
  intro _ _
  exact Earlier.confines

end LongerView
