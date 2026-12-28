import Messages
import Triple
import Subset
namespace TwoSwaps
open Swings OneMore.Swap
def allN (p : Nat → Prop) := ∀ n,p n
def allI (p : Int → Prop) := ∀ x,p x
def allF (p : Feed → Prop) := ∀ f,p f
def allR (p : Row → Prop) := ∀ r,p r
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def iffP (a b : Prop) := a ↔ b
def eqN (a b : Nat) := a=b
def eqI (a b : Int) := a=b
def neN (a b : Nat) := a≠b
def ltN (a b : Nat) := a<b
def leN (a b : Nat) := a≤b
def ltI (a b : Int) := a<b
def leI (a b : Int) := a≤b
def plus := Int.add
def next := Nat.succ
def before (n : Nat) := OneMore.Twins.before n false
def after (n : Nat) := OneMore.Twins.after n false
def same (r s : Row) := r.Perm s
def negOne : Int := -1
def two : Int := 2
def one : Int := 1
def zeroI : Int := 0
def four : Int := 4
def threeI : Int := 3
def deny (p : Prop) := ¬p
def delta := Swings.log
def contains (r : Row) (x : Int) := x∈r
def nonempty (r : Row) := r≠[]
def half (x : Int) := x/2

def ReplyLaw : Prop :=
allN (fun n =>
  implies (leN 3 n)
  (both (Valid (before n))
    (both (Valid (after n))
    (both (Best (net 4 (before n)) 1)
    (both (Best (net 4 (after n)) n)
    (both (ltN 1 n)
    (both (eqI (net 4 (before n) 1) two)
    (both (eqI (net 4 (after n) n) one)
    (allN (fun t =>
  ltI (net 4 (after n) t) (net 4 (before n) 1)))))))))))
def DirectionLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i => allN (fun a => allN (fun b =>
  implies (Best (net c f) a)
  (implies (Best (net c (swap f i)) b)
  (implies (neN a b)
  (either (both (eqN a (next i)) (ltI (net c (swap f i) b) (net c f a)))
    (both (eqN b (next i)) (ltI (net c f a) (net c (swap f i) b)))))))))))
def ReflectLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i =>
  eqI (plus (net c f (next i)) (net c (swap f i) (next i))) (plus (net c f i) (net c f (next (next i)))))))
def NeighborsLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i => allN (fun j =>
  implies (apart i j)
  (both (pulse (net c f) (net c (edit f i j)) i)
    (pulse (net c (edit f i j)) (net c f) j))))))
def LimitsLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i => allN (fun j =>
  implies (apart i j)
  (implies (Best (net c f) (next i))
  (implies (Best (net c (edit f i j)) (next j))
  (both (leI two (dropAt (net c f) (net c (edit f i j)) i))
    (both (leI two (dropAt (net c (edit f i j)) (net c f) j))
    (within (dropAt (net c f) (net c (edit f i j)) i) (dropAt (net c (edit f i j)) (net c f) j) (outcome (net c f) (net c (edit f i j)) i j))))))))))
def ObservedLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i => allN (fun j => allI (fun d => allI (fun h =>
  implies (apart i j)
  (implies (Best (net c f) (next i))
  (implies (Best (net c (edit f i j)) (next j))
  (implies (delta (net c f) (net c (edit f i j)) i j d h)
  (within d h (outcome (net c f) (net c (edit f i j)) i j)))))))))))
def StockLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  implies (leI two d)
  (implies (leI two h)
  (implies (within d h w)
  (both (same (gross (toll d h) (original d h w)) (gross (toll d h) (stock d h)))
    (same (gross (toll d h) (revised d h w)) (gross (toll d h) (stock d h)))))))))
def SwapLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w => allN (fun t =>
  eqI (finish d h w t) (book (toll d h) (revised d h w) t)))))
def ValidLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  implies (leI two d)
  (implies (leI two h)
  (implies (within d h w)
  (both (Valid (start d h w))
    (Valid (finish d h w))))))))
def LogLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  delta (old d h w) (new d h w) 1 4 d h)))
def WinnersLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  implies (leI two d)
  (implies (leI two h)
  (implies (within d h w)
  (both (Best (old d h w) 2)
    (Best (new d h w) 5)))))))
def ValuesLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  both (eqI (old d h w 2) (plus one (half d)))
    (eqI (new d h w 5) (plus (plus one (half d)) w)))))
def SharpLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  iffP (possible d h w) (both (leI two d)
    (both (leI two h)
    (within d h w))))))
def ThreeLaw : Prop :=
allI (fun w =>
  iffP (possible four four w) (either (eqI w negOne) (either (eqI w zeroI) (eqI w one))))
def SceneLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  implies (leI two d)
  (implies (leI two h)
  (implies (within d h w)
  (Scene d h (toll d h) 1 4 (original d h w) w))))))
def ExtraLaw : Prop :=
allI (fun d => allI (fun h => allN (fun c => allN (fun i => allN (fun j => allR (fun r => allI (fun w =>
  implies (Scene d h c i j r w)
  (eqI (changeAt h c i j r) w))))))))
def RoundLaw : Prop :=
allI (fun d => allI (fun h => allN (fun c => allN (fun i => allN (fun j => allR (fun r => allI (fun w =>
  implies (Scene d h c i j r w)
  (both (ltN (send d h c i j r) (count d h))
    (eqI (decode d (send d h c i j r)) w)))))))))
def EnoughLaw : Prop :=
allI (fun d => allI (fun h => allN (fun m =>
  implies (leN (count d h) m)
  (usable d h m (send d h)))))
def PriceLaw : Prop :=
allI (fun d => allI (fun h => allN (fun m =>
  implies (leI two d)
  (implies (leI two h)
  (iffP (priced d h m) (leN (count d h) m))))))
def BlockedLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i => allN (fun j =>
  implies (touch i j)
  (implies (Best (net c f) (next i))
  (deny (Best (net c (edit f i j)) (next j))))))))
def ReverseLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i => allN (fun j => allI (fun d => allI (fun h =>
  implies (touch i j)
  (implies (Best (net c f) (next i))
  (implies (Best (net c (edit f j i)) (next j))
  (implies (delta (net c f) (net c (edit f j i)) i j d h)
  (wide d h (outcome (net c f) (net c (edit f j i)) i j)))))))))))
def TouchLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  implies (leI one d)
  (implies (leI one h)
  (iffP (touching d h w) (wide d h w))))))
def SplitLaw : Prop :=
both (touching threeI threeI negOne) (deny (possible threeI threeI negOne))
def BankLaw : Prop :=
allN (fun c => allR (fun r => allI (fun w =>
  implies (contains r w)
  (same (chosen c r w) (supply c r)))))
def CeilingLaw : Prop :=
allN (fun c => allR (fun r => allN (fun t =>
  implies (interior c r)
  (leI (value c (padding c r) t) zeroI))))
def ReachLaw : Prop :=
allN (fun c => allR (fun r => allI (fun w =>
  implies (interior c r)
  (implies (contains r w)
  (support c r w)))))
def SetLaw : Prop :=
allN (fun c => allR (fun r => allI (fun w =>
  implies (ltN 0 c)
  (implies (interior c r)
  (implies (nonempty r)
  (iffP (support c r w) (contains r w)))))))

theorem reply_law : ReplyLaw := by
  intro _ h;exact OneMore.Twins.one_more_reply h
theorem direction_law : DirectionLaw := by
  intro _ _ _ _ _ p q h;exact direction p q h
theorem reflect_law : ReflectLaw := by
  exact reflect
theorem neighbors_law : NeighborsLaw := by
  intro c f _ _ h;exact pulses c f h
theorem limits_law : LimitsLaw := by
  intro _ _ _ _ a b h;exact limit a b h
theorem observed_law : ObservedLaw := by
  intro _ _ _ _ _ _ a b h l;exact fromLog a b h l
theorem stock_law : StockLaw := by
  intro _ _ _ l r o;exact inventory l r o
theorem swap_law : SwapLaw := by
  exact actual
theorem valid_law : ValidLaw := by
  intro _ _ _ l r o;exact valid l r o
theorem log_law : LogLaw := by
  exact exactLog
theorem winners_law : WinnersLaw := by
  intro _ _ _ l r o;exact winners l r o
theorem values_law : ValuesLaw := by
  intro d h w;exact ⟨(scores d h w).2.2.1,(scores d h w).2.2.2.2.2.2.2⟩
theorem sharp_law : SharpLaw := by
  exact sharp
theorem three_law : ThreeLaw := by
  exact three
theorem scene_law : SceneLaw := by
  intro _ _ _ l r o;exact realized l r o
theorem extra_law : ExtraLaw := by
  intro _ _ _ _ _ _ _ h;exact predict h
theorem round_law : RoundLaw := by
  intro _ _ _ _ _ _ _ h;exact roundTrip h
theorem enough_law : EnoughLaw := by
  intro d h _ u;exact enough d h u
theorem price_law : PriceLaw := by
  exact price
theorem blocked_law : BlockedLaw := by
  intro _ _ _ _ p a;exact firstGone p a
theorem reverse_law : ReverseLaw := by
  intro _ _ _ _ _ _ p a b l;exact touchBound p a b l
theorem touch_law : TouchLaw := by
  exact touchPrice
theorem split_law : SplitLaw := by
  exact exception
theorem bank_law : BankLaw := by
  intro c _ _ p;exact uses c p
theorem ceiling_law : CeilingLaw := by
  intro _ _ t p;exact ceiling p t
theorem reach_law : ReachLaw := by
  intro _ _ _ p e;exact witness p e
theorem set_law : SetLaw := by
  exact arbitrary
end TwoSwaps
