import Audience
namespace Photograph
open TwoCovers ThreeCovers Clues
def allB (p : Bool → Prop) := ∀ b,p b
def allF (p : Album → Prop) := ∀ f,p f
def allP (p : Mask → Prop) := ∀ x,p x
def leN (i j : Nat) := i≤j
def ltN (i j : Nat) := i<j
def eqN (i j : Nat) := i=j
def eqB (i j : Bool) := i=j
def deny (p : Prop) := ¬p
def twice (h : Nat) := 2*h
def anyAnchor (e : Bool) (m d s : Nat) (f : Album) := ∃ a,resilient e m d 1 s a f

def PairLaw : Prop :=
allN (fun m => allN (fun s => implies (below s two)
  (allMask (fun p => allMask (fun q =>
    both (iffP (Known m s (Join p q)) (One m (Join p q)))
      (iffP (Unseen m s (Join p q)) (Zigzag m (Join p q))))))))
def SharpLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s => allN (fun b =>
  implies (below zero d) (implies (below s two)
    (iffP (someWorld (fun f => both (Breaks m d s f) (Limit m d b f)))
      (both (below (plus d d) m) (atMost (plus d d) (nextN b)))))))))
def SplitLaw : Prop :=
allN (fun m => allP (fun p => allN (fun s => allN (fun a => allN (fun i =>
  eqN (plus (diff m p s a i) (Width m (matchesAt p s a i))) (Width m p))))))
def NeighborsLaw : Prop :=
allN (fun m => allP (fun p => allN (fun s => allN (fun a =>
  eqN (plus (diff m p s a a) (diff m p s a (nextN a))) (Width m (away p a))))))
def MissingLaw : Prop :=
allN (fun m => allN (fun h => allN (fun s => allN (fun a => allP (fun p =>
  implies (ltN a m)
  (implies (safe m h s a p)
  (leN (twice h) (Width m (away p a)))))))))
def ExclusionsLaw : Prop :=
allB (fun e => allN (fun m => allN (fun h => allN (fun s => allN (fun a => allP (fun p =>
  implies (ltN a m)
  (implies (eqB (p a) true)
  (iffP (persists e m h s a p) (protect e m h s a p)))))))))
def ActualLaw : Prop :=
allN (fun m => allN (fun h => allN (fun s => allN (fun a => allP (fun p =>
  implies (ltN a m)
  (implies (eqB (p a) true)
  (iffP (persists true m h s a p) (anyActual m h s p))))))))
def ProperLaw : Prop :=
allB (fun e => allN (fun m => allN (fun d => allN (fun h => allN (fun s => allN (fun a => allF (fun f =>
  iffP (resilient e m d h s a f) (allProper e m d h s a f))))))))
def CountsLaw : Prop :=
allB (fun e => allN (fun m => allN (fun d => allN (fun h => allN (fun s => allN (fun a => allF (fun f =>
  iffP (resilient e m d h s a f) (leaks e m d h s a f))))))))
def OrdinaryLaw : Prop :=
allB (fun e => allN (fun m => allN (fun d => allN (fun s =>
  implies (ltN s 2)
  (allF (fun f =>
  iffP (anyAnchor e m d s f) (Breaks m d s f)))))))
def ReturnLaw : Prop :=
allB (fun e => allN (fun m => allN (fun d => allN (fun h => allN (fun s => allN (fun a => allF (fun f => allN (fun i =>
  implies (leaks e m d h s a f)
  (implies (ltN i d)
  (leN (twice h) (Width m (group d a f i))))))))))))
def LimitsLaw : Prop :=
allB (fun e => allN (fun m => allN (fun d => allN (fun h => allN (fun s => allN (fun a => allF (fun f =>
  implies (leaks e m d h s a f)
  (both (leN (plus 1 (times d (twice h))) m)
    (allN (fun i =>
  implies (ltN i d)
  (leN (plus 1 (times d (twice h))) (plus (Width m (f i)) (twice h)))))))))))))
def PlanLaw : Prop :=
allB (fun e => allN (fun s => allN (fun h => allN (fun d => allN (fun m =>
  implies (ltN 0 h)
  (implies (ltN 0 d)
  (implies (ltN (stop h d) m)
  (leaks e m d h s 0 (photos h d)))))))))
def PhotoLaw : Prop :=
allN (fun h => allN (fun d => allN (fun i => allN (fun m =>
  implies (ltN i d)
  (implies (ltN (stop h d) m)
  (eqN (plus (Width m (photos h d i)) (twice h)) (plus (stop h d) 1)))))))
def PriceLaw : Prop :=
allB (fun e => allN (fun m => allN (fun d => allN (fun h => allN (fun s => allN (fun b =>
  implies (ltN 0 d)
  (implies (ltN 0 h)
  (iffP (feasible e m d h s b) (both (leN (plus 1 (times d (twice h))) m)
    (leN (plus 1 (times d (twice h))) (plus b (twice h))))))))))))
def DesignLaw : Prop :=
allB (fun e => allN (fun d => allN (fun h => allN (fun s => allF (fun f =>
  iffP (leaks e (size d h) d h s 0 f) (design (size d h) d h f))))))
def OwnerLaw : Prop :=
allB (fun e => allN (fun d => allN (fun h => allN (fun s => allF (fun f =>
  implies (leaks e (size d h) d h s 0 f)
  (owner (size d h) d f))))))
def TightLaw : Prop :=
allB (fun e => allN (fun d => allN (fun h => allN (fun s => allF (fun f => allN (fun i =>
  implies (leaks e (size d h) d h s 0 f)
  (implies (ltN i d)
  (both (paired (size d h) (f i))
    (eqN (plus (Width (size d h) (f i)) (twice h)) (size d h))))))))))
def ExampleLaw : Prop :=
both (persists false 7 2 0 0 sevenMask)
    (deny (persists true 7 2 0 0 sevenMask))

theorem pair_law : PairLaw := by
  exact TwoCovers.pair_law
theorem sharp_law : SharpLaw := by
  exact ThreeCovers.sharp_law
theorem split_law : SplitLaw := by
  exact Clues.apart
theorem neighbors_law : NeighborsLaw := by
  exact Clues.two_sides
theorem missing_law : MissingLaw := by
  intro _ _ _ _ _; exact Clues.missing
theorem exclusions_law : ExclusionsLaw := by
  intro _ _ _ _ _ _; exact Clues.persists_iff
theorem actual_law : ActualLaw := by
  intro _ _ _ _ _; exact Clues.universal
theorem proper_law : ProperLaw := by
  exact Clues.all_part
theorem counts_law : CountsLaw := by
  exact Clues.counts
theorem ordinary_law : OrdinaryLaw := by
  exact Clues.ordinary
theorem return_law : ReturnLaw := by
  intro _ _ _ _ _ _ _ _; exact Clues.use_group
theorem limits_law : LimitsLaw := by
  intro _ _ _ _ _ _ _; exact Clues.limits
theorem plan_law : PlanLaw := by
  intro e s _ _ _; exact Clues.plan e s
theorem photo_law : PhotoLaw := by
  intro _ _ _ _; exact Clues.width_photo
theorem price_law : PriceLaw := by
  exact Clues.price
theorem design_law : DesignLaw := by
  exact Clues.design_iff
theorem owner_law : OwnerLaw := by
  intro _ _ _ _ _; exact Clues.assigned
theorem tight_law : TightLaw := by
  intro _ _ _ _ _ _; exact Clues.photo_pairs
theorem example_law : ExampleLaw := by
  exact Clues.split_example
end Photograph
