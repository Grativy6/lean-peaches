import HandleTerms
noncomputable section
namespace ReturnTag
abbrev Names := List Nat
def allN (p : Nat → Prop) := ∀ i,p i
def someN (p : Nat → Prop) := ∃ i,p i
def allL (p : Names → Prop) := ∀ xs,p xs
def someL (p : Names → Prop) := ∃ xs,p xs
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def eqN (x y : Nat) := x=y
def leN (x y : Nat) := x≤y
def ltN (x y : Nat) := x<y
def either (p q : Prop) := p ∨ q
def neN (x y : Nat) := x≠y
def addN (x y : Nat) := x+y
def mulN (x y : Nat) := x*y
def power (k : Nat) := 2^k
def len := @List.length Nat
def nodup (xs : Names) := xs.Nodup
def containsN (i : Nat) (xs : Names) := i ∈ xs
def rangeN := List.range
def nilN : Names := []
def consN (i : Nat) (xs : Names) := i :: xs
def negP (p : Prop) := ¬ p
def subN (x y : Nat) := x-y
def divN (x y : Nat) := x/y
def gcdN := Nat.gcd
def bin := Nat.choose
def prime := Nat.Prime
def divides (x y : Nat) := x∣y
def tally := Nat.primeCounting
def afterN := PrimeWorkshop.Column.next
def stopAt := ReturnRoad.start
def riseAt := ReturnRoad.rim
def menu := ReturnRoad.route
def eqL (l r : Names) := l=r
def branch (x y a b : Nat) := if x≤y then a else b
abbrev Sender := Nat → Nat
abbrev Rule := Nat → Nat → Nat
def someF (p : Sender → Prop) := ∃ f,p f
def someD (p : Rule → Prop) := ∃ d,p d
def nextN := Nat.succ

def site : Nat → Nat → Nat :=
  fun n p => nextN (subN n p)

def test : Nat → Nat → Nat → Nat :=
  fun n g i => gcdN g (bin n i)

def prior : Nat → Nat → Nat → Nat :=
  fun n p g => test n g (subN n p)

def later : Nat → Nat → Nat → Nat :=
  fun n p g => test n g (site n p)

def gain : Nat → Nat → Nat → Nat :=
  fun n p g => divN (later n p g) (gcdN (prior n p g) (later n p g))

def shortRow : Nat → Nat → Prop :=
  fun n p => both (prime p) (both (leN p n) (ltN (site n p) p))

def caseOK : Nat → Nat → Nat → Prop :=
  fun n p g => both (shortRow n p) (divides p g)

def clear : Nat → Nat → Nat → Prop :=
  fun n p g => eqN (prior n p g) 1

def listed : Names → Sender → Names → Prop :=
  fun l t r => allN (fun i => given (containsN i l) (containsN (t i) r))

def correct : Nat → Nat → Nat → Nat → Sender → Rule → Prop :=
  fun n p g i t d => both (ltN 0 i) (both (ltN i n) (eqN (d (t i) (test n g i)) p))

def useSite : Nat → Sender → Sender → Rule → Names → Prop :=
  fun v f t d l => allN (fun n => allN (fun p => allN (fun g =>
    given (caseOK n p g) (given (leN (site n p) v) (given (clear n p g)
      (both (containsN (f (site n p)) l) (correct n p g (f (site n p)) t d)))))))

def onList : Nat → Names → Nat → Prop :=
  fun v l c => someF (fun f => someF (fun t => someD (fun d => someL (fun r =>
    both (leN (len r) c) (both (listed l t r) (useSite v f t d l))))))

def fullCase : Nat → Names → Nat → Prop :=
  fun v l c => someF (fun t => someD (fun d => someL (fun r =>
    both (leN (len r) c) (both (listed l t r)
      (allN (fun n => allN (fun p => allN (fun g =>
        given (caseOK n p g) (given (leN (site n p) v) (given (clear n p g)
          (someN (fun i => both (containsN i l) (correct n p g i t d)))))))))))))

def feasible : Nat → Nat → Nat → Prop :=
  fun v b c => someF (fun f => someF (fun t => someD (fun d => someL (fun l => someL (fun r =>
    both (leN (len l) b) (both (leN (len r) c)
      (both (listed l t r) (useSite v f t d l))))))))

def firstList : Names :=
  consN 1 (consN 3 (consN 6 (consN 12 (consN 18 (consN 28 nilN)))))

def secondList : Names :=
  consN 1 (consN 2 (consN 6 (consN 12 (consN 18 (consN 28 nilN)))))

def floorN : Nat → Nat :=
  fun v => branch v 1 v (branch v 3 2 (addN 2 (divN (tally v) 2)))

def bounds : Nat → Nat → Nat → Prop :=
  fun v b c => both (leN (floorN v) b)
    (given (ltN 0 v) (both (leN 1 c) (leN (addN (tally v) 1) (addN b c))))

def between : Nat → Nat → Prop :=
  fun v j => both (leN (riseAt j) v) (ltN v (stopAt j))

def EarliestLaw : Prop :=
  allN (fun n => allN (fun p => allN (fun g =>
    given (caseOK n p g) (
    both (ltN 0 (site n p)) (both (ltN (site n p) n)
    (both (divides p (later n p g)) (allN (fun i => given (ltN 0 i) (given (ltN i n)
      (given (divides p (test n g i)) (leN (site n p) i)))))))))))

def CatchLaw : Prop :=
  allN (fun n => allN (fun p => allN (fun g =>
    given (caseOK n p g) (
    eqN (gain n p g) p))))

def DetectLaw : Prop :=
  allN (fun n => allN (fun p => allN (fun g =>
    given (shortRow n p) (
    eqN (gain n p g) (gcdN g p)))))

def BoundaryLaw : Prop :=
  allN (fun p => allN (fun i => allN (fun g =>
    given (prime p) (given (ltN i (subN (mulN 2 p) 1)) (
    negP (divides p (test (subN (mulN 2 p) 1) g i)))))))

def SameHandleLaw : Prop :=
  both (eqN (test 12 77 5) 11) (both (eqN (test 12 77 6) 77)
    (both (eqN (test 16 77 5) 7) (eqN (test 16 77 6) 77)))

def CollisionLaw : Prop :=
  both (clear 7 7 77) (both (clear 18 11 77)
    (both (eqN (test 7 77 1) 7) (eqN (test 18 77 12) 7)))

def BothPlansLaw : Prop :=
  both (eqN (len firstList) 6) (both (eqN (len secondList) 6)
    (both (onList 23 firstList 5) (onList 23 secondList 4)))

def FirstLaw : Prop :=
  allN (fun c =>
    iffP (fullCase 23 firstList c) (leN 5 c))

def SwapLaw : Prop :=
  allN (fun c =>
    iffP (fullCase 23 secondList c) (leN 4 c))

def OriginalTradeLaw : Prop :=
  allN (fun b => allN (fun c =>
    iffP (feasible 23 b c) (both (leN 6 b) (both (leN 1 c) (leN 10 (addN b c))))))

def NextPairLaw : Prop :=
  allN (fun s => given (leN 6 s) (
    leN (afterN (afterN s)) (mulN 2 s)))

def AllRangesLaw : Prop :=
  allN (fun v => allN (fun b => allN (fun c =>
    iffP (feasible v b c) (bounds v b c))))

def StagesLaw : Prop :=
  allN (fun j =>
    both (eqN (stopAt 0) 7) (both (eqN (stopAt (nextN j)) (afterN (afterN (stopAt j))))
    (both (eqN (riseAt 0) 4) (eqN (riseAt (nextN j)) (stopAt j)))))

def MenusLaw : Prop :=
  allN (fun a => allN (fun j =>
    both (eqL (menu a 0) (consN 1 (consN a (consN 6 nilN))))
    (both (eqL (menu a (nextN j)) (consN (subN (stopAt (nextN j)) 1) (menu a j)))
      (eqN (len (menu a j)) (addN 3 j)))))

def ThresholdLaw : Prop :=
  allN (fun v => allN (fun j => given (between v j) (
    eqN (floorN v) (addN 3 j))))

def RecurrenceLaw : Prop :=
  allN (fun j => allN (fun v => allN (fun c =>
    given (between v j) (
    both (iffP (fullCase v (menu 3 j) c) (leN (addN j 2) c))
    (iffP (fullCase v (menu 2 j) c) (leN (addN j 1) c))))))

theorem earliest_law : EarliestLaw := by
  intro n p g h
  have a := PrimeWorkshop.Handle.earliest h.1 h.2
  exact ⟨a.1.1,a.1.2.1,a.1.2.2,fun _ l u hit => a.2 ⟨l,u,hit⟩⟩

theorem catch_law : CatchLaw := by
  intro n p g h
  exact PrimeWorkshop.Handle.recover h.1 h.2

theorem detect_law : DetectLaw := by
  intro n p g h
  exact PrimeWorkshop.Handle.detect h g

theorem boundary_law : BoundaryLaw := by
  intro p i g h l
  exact ReturnRoad.empty_band h l g

theorem same_handle_law : SameHandleLaw := by
  exact ReturnRoad.two_cases

theorem collision_law : CollisionLaw := by
  obtain ⟨a,b,_,_,c,d,_⟩ := PrimeWorkshop.Column.same_reading
  exact ⟨a,b,c,d⟩

theorem both_plans_law : BothPlansLaw := by
  exact ⟨rfl,rfl,ReturnRoad.ready_old,ReturnRoad.ready_new⟩

theorem first_law : FirstLaw := by
  intro c
  change ReturnRoad.fixedList 23 [1,3,6,12,18,28] c ↔ 5≤c
  rw [ReturnRoad.whole_case,ReturnRoad.fixed,ReturnRoad.old_set]
  exact PrimeWorkshop.Column.fixed_greedy c

theorem swap_law : SwapLaw := by
  intro c
  change ReturnRoad.fixedList 23 [1,2,6,12,18,28] c ↔ 4≤c
  rw [ReturnRoad.whole_case,ReturnRoad.fixed,ReturnRoad.new_set]
  exact PrimeWorkshop.Column.fixed_swap c

theorem original_trade_law : OriginalTradeLaw := by
  intro b c
  exact (ReturnRoad.by_start 23 b c).trans (PrimeWorkshop.Column.exact_trade b c)

theorem next_pair_law : NextPairLaw := by
  intro s h
  exact TwoMore.twice h

theorem all_ranges_law : AllRangesLaw := by
  intro v b c
  exact (ReturnRoad.by_start v b c).trans (ReturnRoad.trade v b c)

theorem stages_law : StagesLaw := by
  intro j
  exact ⟨PrimeWorkshop.Column.greedy_endpoints.2.2.2.1,ReturnRoad.step j,rfl,rfl⟩

theorem menus_law : MenusLaw := by
  intro a j
  exact ⟨rfl,rfl,ReturnRoad.length_exact a j⟩

theorem threshold_law : ThresholdLaw := by
  intro v j h
  exact ReturnRoad.threshold h.1 h.2

theorem recurrence_law : RecurrenceLaw := by
  intro j v c h
  obtain ⟨a,b⟩ := ReturnRoad.recurring j
  exact ⟨(ReturnRoad.whole_case v c _).trans (ReturnRoad.cost a h.1 h.2),
    (ReturnRoad.whole_case v c _).trans (ReturnRoad.cost b h.1 h.2)⟩

end ReturnTag
