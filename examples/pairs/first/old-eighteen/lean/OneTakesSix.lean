import WrongSix
noncomputable section
namespace OneTakesSix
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
def remN (x y : Nat) := x%y
def prime := Nat.Prime
def divides (x y : Nat) := x∣y
def period := Nat.lcmUpto
def count (n : Nat) := Window.K.ways n 16
def pascal (n : Nat) := ∑ j ∈ Finset.range 17, n.choose j
def firstMod := Window.Hundred.codeBase
abbrev Plan := Window.Hundred.Quiz
def allT (p : Plan → Prop) := ∀ t,p t
def someT (p : Plan → Prop) := ∃ t,p t
def ask := Window.Hundred.Quiz.ask
def done := Window.Hundred.Quiz.done
def reply := Window.Hundred.answer
def depth := Window.Hundred.depth
def used (d b : Nat) (t : Plan) := d ∈ Window.Hundred.seen b t

def old : Nat → Prop :=
  fun r => either (leN r 16) (eqN r 32)

def passes : Nat → Nat → Prop :=
  fun m b => someN (fun n => allN (fun q =>
    given (prime q) (given (ltN 16 q)
      (given (eqN (remN (power m) q) (remN 1 q))
        (eqN (remN (count n) q) (remN (power b) q))))))

def tight : Nat → Prop :=
  fun m => allN (fun b => given (passes m b) (old (remN b m)))

def realized : Nat → Nat → Prop :=
  fun m r => someN (fun n => someN (fun b =>
    both (eqN (count n) (power b)) (eqN (remN b m) r)))

def valid : Nat → Plan → Prop :=
  fun m t => allN (fun b => given (passes m b) (eqN (reply b t) (remN b m)))

def alike : Nat → Nat → Nat → Prop :=
  fun b c h => allN (fun d =>
    given (leN d h) (iffP (divides d b) (divides d c)))

def certain : Nat → Nat → Prop :=
  fun m h => allN (fun b => allN (fun c =>
    given (passes m b) (given (passes m c)
      (given (alike b c h) (eqN (remN b m) (remN c m))))))

def fixed : Nat → Names → Prop :=
  fun m xs => allN (fun b => allN (fun c =>
    given (passes m b) (given (passes m c)
      (given (allN (fun d => given (containsN d xs) (iffP (divides d b) (divides d c))))
        (eqN (remN b m) (remN c m))))))

def treeBudget : Nat → Nat → Prop :=
  fun m k => someT (fun t => both (valid m t) (leN (depth t) k))

def listBudget : Nat → Nat → Prop :=
  fun m k => someL (fun xs => both (fixed m xs) (leN (len xs) k))

def guide : Plan :=
  ask 2
    (ask 4
      (ask 8
        (ask 16 (ask 32 (ask 3 (done 0) (done 32)) (done 16)) (done 8))
        (ask 3 (done 12) (done 4)))
      (ask 3 (done 6) (ask 5 (done 10) (ask 7 (done 14) (done 2)))))
    (ask 3
      (ask 9 (done 9) (ask 5 (done 15) (done 3)))
      (ask 5 (done 5) (ask 7 (done 7) (ask 11 (done 11) (ask 13 (done 13) (done 1))))))

def axes : Names :=
  consN 2 (consN 3 (consN 4 (consN 5 (consN 7 (consN 8 (consN 9 (consN 11 (consN 13 (consN 16 (consN 32 nilN))))))))))

def firstSix : Names :=
  consN 2 (consN 3 (consN 5 (consN 7 (consN 11 (consN 13 nilN)))))

def counter : Nat :=
  addN (period 16) 32

def needs : Nat → Prop :=
  fun m => divides firstMod m

def StandardLaw : Prop :=
  allN (fun n =>
    eqN (count n) (pascal n))

def ExactLaw : Prop :=
  allN (fun m => allN (fun r => given (tight m) (
    given (ltN 32 m) (
    iffP (realized m r) (old r)))))

def PeriodsLaw : Prop :=
  both (tight (period 16)) (both (tight (period 32)) (tight (period 100)))

def RangeLabelsLaw : Prop :=
  allN (fun n => allN (fun r => given (both (leN 16 n) (leN n 100)) (
    given (either (eqN n 16) (leN 32 n)) (
    iffP (realized (period n) r) (old r)))))

def RealCountLaw : Prop :=
  allN (fun n => allN (fun b => given (eqN (pascal n) (power b)) (
    old (remN b (period 32)))))

def BasisLaw : Prop :=
  eqN firstMod (mulN 32 (mulN 9 (mulN 5 (mulN 7 (mulN 11 13)))))

def PairLaw : Prop :=
  allN (fun m => allN (fun x => allN (fun p =>
    allN (fun h => given (ltN 32 m) (given (ltN 0 x) (
    given (prime p) (given (old x) (given (old (mulN x p)) (
    given (divides x m) (given (negP (divides (mulN x p) m)) (
    someN (fun y => both (passes m x) (both (passes m y)
      (both (eqN (remN x m) x) (both (eqN (remN y m) (mulN x p)) (alike x y h))))))))))))))))

def NecessaryLaw : Prop :=
  allN (fun m => allN (fun h => given (ltN 32 m) (
    given (certain m h) (
    needs m))))

def CharacterLaw : Prop :=
  allN (fun m => given (ltN 32 m) (given (tight m) (
    iffP (someN (fun h => certain m h)) (needs m))))

def AdaptiveLaw : Prop :=
  allN (fun m => allN (fun k => given (ltN 32 m) (
    given (tight m) (
    iffP (treeBudget m k) (both (needs m) (leN 6 k))))))

def FixedLaw : Prop :=
  allN (fun m => allN (fun k => given (ltN 32 m) (
    given (tight m) (
    iffP (listBudget m k) (both (needs m) (leN 11 k))))))

def EndpointsLaw : Prop :=
  allN (fun n => allN (fun k => given (both (leN 16 n) (leN n 100)) (
    both (iffP (treeBudget (period n) k) (both (leN 32 n) (leN 6 k)))
      (iffP (listBudget (period n) k) (both (leN 32 n) (leN 11 k))))))

def SmallestLaw : Prop :=
  allN (fun m => given (ltN 32 m) (given (someT (fun t => valid m t)) (
    leN firstMod m)))

def FirstWorksLaw : Prop :=
  treeBudget firstMod 6

def RouteLaw : Prop :=
  allN (fun m => allT (fun t => allN (fun d =>
    given (ltN 32 m) (given (valid m t) (given (containsN d firstSix) (
    used d 1 t))))))

def CompulsoryLaw : Prop :=
  allN (fun m => allL (fun xs => allN (fun d =>
    given (ltN 32 m) (given (fixed m xs) (given (containsN d axes) (
    containsN d xs))))))

def GuideLaw : Prop :=
  both (valid (period 100) guide) (both (eqN (depth guide) 6)
    (both (fixed (period 100) axes) (eqN (len axes) 11)))

def PricesLaw : Prop :=
  both (allT (fun t => given (valid (period 100) t) (leN 6 (depth t))))
    (allL (fun xs => given (fixed (period 100) xs) (leN 11 (len xs))))

def NoBoundLaw : Prop :=
  allN (fun h =>
    negP (certain (period 16) h))

def TrapLaw : Prop :=
  both (passes (period 16) 16) (both (passes (period 16) counter)
    (both (eqN (remN 16 (period 16)) 16) (both (eqN (remN counter (period 16)) 32)
      (both (eqN (reply 16 guide) 16) (eqN (reply counter guide) 16)))))

def TieLaw : Prop :=
  both (alike 16 counter 106) (negP (iffP (divides 107 16) (divides 107 counter)))

def OutlierLaw : Prop :=
  both (eqN (reply 17 guide) 1) (negP (passes (period 100) 17))

theorem standard_law : StandardLaw := by
  intro n
  exact Window.Center.standard_count n 16

theorem exact_law : ExactLaw := by
  intro m r h size
  exact Window.Exponents.exact_residues h size

theorem periods_law : PeriodsLaw := by
  have lift (m : ℕ) (h : Window.Exponents.Tight m) : tight m := h
  exact ⟨lift _ DivisorDesk.table16,lift _ DivisorDesk.table32,lift _ Window.Hundred.at_hundred⟩

theorem range_labels_law : RangeLabelsLaw := by
  intro n r cap h
  rcases h with a|a
  · change n=16 at a
    subst n
    exact Window.Exponents.exact_residues DivisorDesk.table16
      (DivisorDesk.early (n:=16) (by decide)).1
  · obtain ⟨hi,_,t⟩ := DivisorDesk.late ⟨a,cap.2⟩
    exact Window.Exponents.exact_residues t hi

theorem real_count_law : RealCountLaw := by
  intro n b e
  change Window.Exponents.original (b % Nat.lcmUpto 32)
  rw [Window.Exponents.thirty_two_period]
  exact Window.Exponents.ordinary (n:=n) e

theorem basis_law : BasisLaw := by
  exact Eq.refl Window.Hundred.codeBase

theorem pair_law : PairLaw := by
  intro m x p h g a b c d e f
  exact DivisorDesk.collision g a b c d e f h

theorem necessary_law : NecessaryLaw := by
  intro m h big ok
  exact DivisorDesk.necessary big ok

theorem character_law : CharacterLaw := by
  intro m a b
  exact DivisorDesk.exactly a b

theorem adaptive_law : AdaptiveLaw := by
  intro m k a b
  exact DivisorDesk.cost_tree a b k

theorem fixed_law : FixedLaw := by
  intro m k a b
  exact DivisorDesk.cost_list a b k

theorem endpoints_law : EndpointsLaw := by
  intro n k cap
  exact DivisorDesk.interval cap k

theorem smallest_law : SmallestLaw := by
  intro m h a
  exact DivisorDesk.least_possible m h a

theorem first_works_law : FirstWorksLaw := by
  have lift (m k : ℕ) (h : ∃ T, Window.Hundred.valid m T ∧ Window.Hundred.depth T ≤ k) :
      treeBudget m k := h
  exact lift _ _ DivisorDesk.first_possible

theorem route_law : RouteLaw := by
  intro m t d a b v
  have mem : d ∈ Window.Hundred.firstSix := by
    simpa [Window.Hundred.firstSix] using (show d ∈ [2,3,5,7,11,13] from v)
  exact Window.Hundred.forced_route a b mem

theorem compulsory_law : CompulsoryLaw := by
  intro m xs d h ok v
  have mem : d ∈ Window.Hundred.eleven := by
    simpa [Window.Hundred.eleven] using (show d ∈ [2,3,4,5,7,8,9,11,13,16,32] from v)
  exact List.mem_toFinset.mp (Window.Hundred.compulsory h ((DivisorDesk.as_set m xs).mp ok) mem)

theorem guide_law : GuideLaw := by
  have left (m : ℕ) (h : Window.Hundred.valid m Window.Hundred.six) : valid m guide := h
  have right (m : ℕ) (h : DivisorDesk.works m [2,3,4,5,7,8,9,11,13,16,32]) : fixed m axes := h
  unfold GuideLaw period
  rw [Window.Hundred.is_lcm]
  exact ⟨left _ (Window.Hundred.adaptive Window.Hundred.proved Window.Hundred.prices.2.2),
    Window.Hundred.table.1,right _ DivisorDesk.works_set,rfl⟩

theorem prices_law : PricesLaw := by
  have left (m : ℕ) (u : ∀ T, Window.Hundred.valid m T → 6 ≤ Window.Hundred.depth T) :
      allT (fun t => given (valid m t) (leN 6 (depth t))) := u
  have right (m : ℕ) (u : ∀ xs : List ℕ, DivisorDesk.works m xs → 11 ≤ xs.length) :
      allL (fun xs => given (fixed m xs) (leN 11 (len xs))) := u
  unfold PricesLaw period
  rw [Window.Hundred.is_lcm]
  exact ⟨left _ DivisorDesk.five_fails,right _ DivisorDesk.list_lower⟩

theorem no_bound_law : NoBoundLaw := by
  intro h
  have no (m : ℕ) (u : ¬DivisorDesk.resolves m h) : negP (certain m h) := u
  unfold period
  rw [Window.Exponents.sixteen_period]
  exact no _ (DivisorDesk.no_finite h)

theorem trap_law : TrapLaw := by
  have lift (m b : ℕ) (h : Window.Exponents.Observed 16 m b) : passes m b := h
  obtain ⟨a,b,t⟩ := DivisorDesk.trouble
  exact ⟨lift _ _ a,lift _ _ b,t⟩

theorem tie_law : TieLaw := by
  exact DivisorDesk.last_tie

theorem outlier_law : OutlierLaw := by
  have lift (m b : ℕ) (h : ¬Window.Exponents.Observed 16 m b) : negP (passes m b) := h
  unfold OutlierLaw period
  rw [Window.Hundred.is_lcm]
  exact ⟨DivisorDesk.fake.1,lift _ _ DivisorDesk.fake.2⟩

end OneTakesSix
