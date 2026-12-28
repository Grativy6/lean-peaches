import SwappedEnds
open Stripes Stripes.Run Stripes.Lifted Stripes.Reflection
noncomputable section

namespace Folding

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def allMap (f : (Nat → Nat) → Prop) := ∀ p, f p
def plusN (a b : Nat) := a+b
def nextN (a : Nat) := a+1
def shape := Shape
def inside (A d : Nat) := A<2^d
def exactAt := Fold.agree
def tight := shared
def ends := Fold.signal
def transfer (a n r x y w v : Nat) := ∃ A C D E F, Prefix A a n ∧ r<2 ∧
  Row A (start a r) (rate a r) x C D w ∧ Row (A+2^n) (start a r) (rate a r) y E F v
def valid := Fold.localOK
def descends := Fold.down
def reaches := Fold.far
def reflects := Fold.reflects
def official (A d : Nat) (t l r g : Fold.Word) :=
  t=Fold.top A d ∧ l=Fold.left A d ∧ r=Fold.right A d ∧ g=Fold.lossAt A d
def climbs := Fold.rising
def drops := Fold.falling
def lastAt := Fold.last
def samePage := Fold.compatible
def lowWord := Fold.code
def base := Fold.family
def paired := Paired
def address := headAt

def Step : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
fun a n r x y w v => both (ltN (tight a r n) w) (both (ltN (tight a r n) v)
 (exactAt x y (tight a r n)))

def OriginalLaw : Prop :=
allN (fun a => allN (fun n => allN (fun r => allN (fun x => allN (fun y =>
 allN (fun w => allN (fun v => implies (transfer a n r x y w v) (Step a n r x y w v))))))))

def LocalLaw : Prop :=
allN (fun a => allN (fun n => allN (fun r => allN (fun x => allN (fun y =>
 allN (fun w => allN (fun v => implies (ends a n r x y w v) (Step a n r x y w v))))))))

def StepsLaw : Prop :=
allN (fun n => both (eqN (tight 138 0 n) (plusN n 4))
  (both (eqN (tight 394 0 n) (nextN n))
    (both (eqN (tight 650 0 n) (nextN n))
      (both (eqN (tight 138 1 n) n) (both (eqN (tight 394 1 n) n) (eqN (tight 650 1 n) n))))))

def AcrossLaw : Prop :=
allN (fun x => allN (fun y => allN (fun z => allN (fun i => allN (fun j =>
 implies (exactAt x y i) (implies (exactAt y z j) (implies (ltN i j) (exactAt x z i))))))))

def SwapLaw : Prop :=
allN (fun a => allN (fun m => allN (fun j => allN (fun x => allN (fun y =>
 allN (fun z => allN (fun d => implies (base a) (implies (ltN 40 m)
 (implies (exactAt x y j) (implies (paired (address a m) (plusN j 1) y z)
 (iffP (both (inside (address a m) d) (paired (address a m) d x z))
 (both (leN m d) (leN d j)))))))))))))

def SplitLaw : Prop :=
allN (fun a => allN (fun n => allN (fun p => allN (fun d =>
 allMap (fun t => allMap (fun l => allMap (fun r => allMap (fun g =>
 implies (shape a n p) (implies (inside a d) (implies (official a d t l r g)
 (reflects a d t l r g)))))))))))

def BothLaw : Prop :=
allN (fun a => allN (fun d => allMap (fun t => allMap (fun l =>
 allMap (fun r => allMap (fun g => implies (valid t l r g)
 (iffP (reflects a d t l r g) (both (descends d t l g) (reaches a d t l g)))))))))

def ControlsLaw : Prop :=
allN (fun a => allN (fun d => both (climbs a d) (drops a d)))

def CenterLaw : Prop :=
allN (fun a => allN (fun b => allN (fun x => allN (fun y =>
 allN (fun h => allN (fun d => implies (lowWord a 0 x) (implies (lowWord b 1 y)
 (iffP (samePage h d x y)
 (both (eqN h 10) (both (leN 4 d) (leN d (lastAt a b))))))))))))

def TenLaw : Prop :=
allN (fun a => allN (fun b => allN (fun x => allN (fun y => allN (fun h =>
 implies (lowWord a 0 x) (implies (lowWord b 1 y) (iffP (samePage h 10 x y)
 (both (eqN h 10) (both (eqN a 138) (eqN b 394))))))))))

def GridLaw : Prop :=
both (eqN (lastAt 138 138) 7) (both (eqN (lastAt 138 394) 10) (both (eqN (lastAt 138 650) 7)
 (both (eqN (lastAt 394 138) 9) (both (eqN (lastAt 394 394) 7) (both (eqN (lastAt 394 650) 9)
 (both (eqN (lastAt 650 138) 7) (both (eqN (lastAt 650 394) 9) (eqN (lastAt 650 650) 7))))))))

theorem original_law : OriginalLaw := by
  intro a n r x y w v inputs
  obtain ⟨A,C,D,E,F,h,b,l,p⟩ := inputs
  exact Stripes.Lifted.neighbours h b l p

theorem local_law : LocalLaw := by
  intro _ _ _ _ _ _ _ h
  exact Fold.boundary h

theorem steps_law : StepsLaw := by
  intro n
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem across_law : AcrossLaw := by
  intro _ _ _ _ _ l r lt
  exact Fold.chain l r lt

theorem swap_law : SwapLaw := by
  intro _ _ _ _ _ _ _ f h l p
  exact Fold.stale f h l p

theorem split_law : SplitLaw := by
  intro a n p d t l r g s u eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  intro i j pair
  obtain ⟨e,x,y⟩ := Stripes.Reflection.reflect s u pair
  exact ⟨⟨fun h => (e.mp ⟨u,h⟩).2,fun h => (e.mpr ⟨u,h⟩).2⟩,x,y⟩

theorem both_law : BothLaw := by
  intro _ _ _ _ _ _ h
  exact Fold.two_legs h

theorem controls_law : ControlsLaw := by
  exact Fold.controls

theorem center_law : CenterLaw := by
  intro _ _ _ _ _ _ a b
  exact Fold.window a b

theorem ten_law : TenLaw := by
  intro _ _ _ _ _ a b
  exact Fold.uniquely_ten a b

theorem grid_law : GridLaw := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Folding
