import Badges
namespace OneSwap

abbrev Plan := Track.Plan
abbrev Rule := LocalRule.Rule
abbrev Unary := Nat → Bool
def allN (f : Nat → Prop) := ∀ i, f i
def allPlans (f : Plan → Prop) := ∀ s, f s
def allRules (f : Rule → Prop) := ∀ r, f r
def someRule (f : Rule → Prop) := ∃ r, f r
def allUnary (f : Unary → Prop) := ∀ r, f r
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def given (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def deny (p : Prop) := ¬p
def eqN (a b : Nat) := a=b
def leN (a b : Nat) := a≤b
def ltN (a b : Nat) := a<b
def inc (a : Nat) := a+1
def legal := Track.legal
def valid := Track.valid
def label := Track.tag
def uses := Usage.uses
def price := Track.price
def fits := Track.accepts
def swap := Track.swap
def base := Orders.descending
def reverse := Orders.backwards
def low := Orders.shortest
def patternAt := Edges.prototype
def choice := LocalRule.choose
def changed := Descending.change
def decideWith := LocalRule.decision
def unary (i : Nat) (r : Unary) := LocalRule.onlyOne 7 i r
def yes (r : Rule) (a b : Nat) := r a b=true
def no (r : Rule) (a b : Nat) := r a b=false
def enough := Badges.enough
def encode := Badges.encode
def reader := Badges.reader
def observe := Badges.observe
def smallCode := Badges.smallCode

def same : Plan → Plan → Prop :=
  fun s v => allN (fun i => given (leN i 16) (eqN (label s i) (label v i)))

def sameUse : Plan → Plan → Prop :=
  fun s v => allN (fun a => given (ltN a 17) (eqN (uses s a) (uses v a)))

def atJoin : Nat → Prop :=
  fun t => both (leN 1 t) (ltN t 16)

def high : Plan → Prop :=
  fun s => ltN 512 (price s)

def center : Nat → Prop :=
  fun t => either (eqN t 7) (eqN t 8)

def always : Nat → Prop :=
  fun t => allPlans (fun s => given (valid s) (given (high s) (fits (swap s t) 512)))

def works : Nat → Rule → Prop :=
  fun t r => allPlans (fun s => given (valid s) (fits (decideWith s t r) 512))

def transitive : Rule → Prop :=
  fun r => allN (fun x => allN (fun y => allN (fun z =>
    given (yes r x y) (given (yes r y z) (yes r x z)))))

def LayoutLaw : Prop :=
  allPlans (fun s => allN (fun n =>
    given (legal s) (iffP (fits s n) (leN (price s) n))))

def FlipLaw : Prop :=
  allN (fun n => both (sameUse base reverse)
    (both (iffP (fits base n) (leN 529 n))
          (iffP (fits reverse n) (leN 321 n))))

def UsageLaw : Prop :=
  allPlans (fun s => iffP (valid s) (sameUse s base))

def BoundLaw : Prop :=
  both (allPlans (fun s => both (leN 273 (price s)) (leN (price s) 529)))
    (both (valid base) (both (valid reverse) (both (valid low)
      (both (eqN (price base) 529) (both (eqN (price reverse) 321) (eqN (price low) 273))))))

def KeepLaw : Prop :=
  allPlans (fun s => allN (fun t => given (valid s) (given (atJoin t)
    (both (valid (swap s t)) (sameUse s (swap s t))))))

def PairLaw : Prop :=
  allN (fun i => allN (fun j => given (leN 1 i) (given (ltN i j) (given (leN j 16)
    (both (valid (changed i j))
      (both (iffP (fits (changed i j) 512) (deny (eqN i 15)))
        (given (eqN i 15) (eqN (price (changed i j)) 514))))))))

def AdjacentLaw : Prop :=
  allN (fun i => given (leN 1 i) (given (ltN i 15)
    (eqN (price (swap base i)) 512)))

def ClassLaw : Prop :=
  allPlans (fun s => allN (fun t => given (valid s) (given (atJoin t)
    (iffP (both (high s) (high (swap s t)))
      (both (deny (center t))
        (either (same s (patternAt t)) (same (swap s t) (patternAt t))))))))

def WitnessLaw : Prop :=
  allN (fun t => given (atJoin t) (given (deny (center t))
    (both (valid (patternAt t)) (both (high (patternAt t))
      (both (high (swap (patternAt t) t))
            (deny (same (patternAt t) (swap (patternAt t) t))))))))

def CenterLaw : Prop :=
  allN (fun t => given (atJoin t) (iffP (always t) (center t)))

def LocalLaw : Prop :=
  works 7 choice

def UniqueLaw : Prop :=
  allN (fun t => given (atJoin t)
    (iffP (someRule (fun r => works t r)) (eqN t 7)))

def SingleLaw : Prop :=
  allN (fun i => allUnary (fun r => deny (unary i r)))

def CycleLaw : Prop :=
  allRules (fun r => given (works 7 r)
    (both (yes r 3 1) (both (yes r 1 5) (both (yes r 5 3)
     (both (no r 1 3) (both (no r 5 1) (no r 3 5)))))))

def SortLaw : Prop :=
  allRules (fun r => given (transitive r) (deny (works 7 r)))

def ReducedLaw : Prop :=
  both (smallCode 10 encode) (works 7 (observe encode reader))

def CodeLaw : Prop :=
  allN (fun c => iffP (enough c) (leN 10 c))

theorem layout_law : LayoutLaw := by
  exact Track.optimum

theorem flip_law : FlipLaw := by
  intro n
  obtain ⟨sameCounts,left,right⟩ := Orders.flip n
  refine ⟨?_,left,right⟩
  intro a l
  unfold eqN uses base reverse Usage.uses
  unfold ltN at l
  rw [dite_eq_left l,dite_eq_left l,sameCounts]

theorem usage_law : UsageLaw := by
  exact Usage.counts

theorem bound_law : BoundLaw := by
  exact ⟨Track.bounds,Orders.endpoints⟩

theorem keep_law : KeepLaw := by
  intro s t V T
  exact ⟨Track.preserved T V,Usage.unchanged s t V T⟩

theorem pair_law : PairLaw := by
  exact Descending.pairs

theorem adjacent_law : AdjacentLaw := by
  exact Descending.adjacent

theorem class_law : ClassLaw := by
  exact Orders.classification

theorem witness_law : WitnessLaw := by
  intro t T N
  obtain ⟨v,a,b⟩ := Orders.witness t T N
  exact ⟨v,a,b,Descending.distinct t T N⟩

theorem center_law : CenterLaw := by
  exact Orders.central

theorem local_law : LocalLaw := by
  exact LocalRule.ready

theorem unique_law : UniqueLaw := by
  exact LocalRule.unique

theorem single_law : SingleLaw := by
  exact LocalRule.not_single

theorem cycle_law : CycleLaw := by
  exact fun _ => LocalRule.cycle

theorem sort_law : SortLaw := by
  intro r t w
  obtain ⟨a,b,_,_,_,c⟩ := cycle_law r w
  have h := t 3 1 5 a b
  unfold yes at h
  unfold no at c
  rw [h] at c
  cases c

theorem reduced_law : ReducedLaw := by
  exact ⟨Badges.short,Badges.ready⟩

theorem code_law : CodeLaw := by
  exact Badges.minimum
end OneSwap
