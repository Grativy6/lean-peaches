import HalfTurn
namespace FinalReading
open Window.K Window.Warning Window.Periods
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def allN (p : ℕ → Prop) := ∀ n,p n
def someN (p : ℕ → Prop) := ∃ n,p n
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def iffP (p q : Prop) := p ↔ q
def given (p q : Prop) := p → q
def deny (p : Prop) := ¬p
def eqN (a b : ℕ) := a=b
def leN (a b : ℕ) := a≤b
def ltN (a b : ℕ) := a<b
def addN (a b : ℕ) := a+b
def subN (a b : ℕ) := a-b
def timesN (a b : ℕ) := a*b
def powN (a b : ℕ) := a^b
def divides (a b : ℕ) := a∣b
def isPrime := Nat.Prime
def round := Window.Periods.period
def load := Window.Periods.surcharge
def voice := Window.Periods.Agree
def value (m k n : ℕ) := ways n k % m
def bin (d i : ℕ) := Nat.choose d i
def halfMove := HalfTurn.move
def rest := HalfTurn.rest
def cost3 := ThirdColumn.bill3
def remainder (n d : ℕ) := n%d

def run : Nat → Nat → Nat → Nat → Nat → Prop :=
  fun m k d n w => allN (fun i => given (ltN i w) (voice m k d (addN n i)))

def tail : Nat → Nat → Nat → Nat → Prop :=
  fun m k d n => allN (fun x => given (leN n x) (voice m k d x))

def tricky : Nat → Nat → Prop :=
  fun m k => someN (fun n => someN (fun d =>
    both (run m k d n (subN k 1)) (deny (tail m k d n))))

def single : Nat → Nat → Prop :=
  fun p m => both (divides p m) (deny (divides (timesN p p) m))

def special : Nat → Prop :=
  fun m => either (single 2 m) (single 3 m)

def tiny : Nat → Prop :=
  fun m => someN (fun d => both (ltN d (timesN 6 m))
    (both (deny (divides m d)) (divides (timesN 6 m) (cost3 d))))

def works : Nat → Nat → Prop :=
  fun k w => allN (fun m => allN (fun n => allN (fun d =>
    given (run m k d n w) (tail m k d n))))

def ReadingLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun d => allN (fun n =>
    iffP (voice m k d n) (eqN (value m k (addN n d)) (value m k n))))))

def ColumnLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun d => allN (fun n =>
    iffP (run m k d n k) (allN (fun i => given (ltN 0 i) (given (leN i k) (divides m (bin d i)))))))))

def ProductLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun x => given (ltN 0 m) (given (ltN 0 k)
    (iffP (divides (load m k) x) (allN (fun p => allN (fun j =>
      given (isPrime p) (given (divides p m) (given (leN (powN p j) k) (divides (powN p j) x)))))))))))

def TurnLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun d => allN (fun n =>
    both (iffP (run m k d n k) (divides (round m k) d))
         (iffP (tail m k d n) (divides (round m k) d))))))

def LeastLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun n => given (ltN 0 m)
    (both (both (ltN 0 (round m k)) (tail m k (round m k) n))
          (allN (fun d => given (both (ltN 0 d) (tail m k d n)) (leN (round m k) d)))))))

def UniformLaw : Prop :=
  allN (fun k => allN (fun w => iffP (works k w) (leN k w)))

def LastLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun n => allN (fun d =>
    given (ltN 0 k) (given (run m k d n (subN k 1))
      (iffP (voice m k d (addN n (subN k 1))) (divides m d)))))))

def TailLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun a => allN (fun b =>
    given (ltN 0 m) (given (tricky m k)
      (someN (fun n => someN (fun d => both (leN a n) (both (leN b d)
        (both (run m k d n (subN k 1)) (deny (tail m k d n))))))))))))

def SmallLaw : Prop :=
  allN (fun m => allN (fun k => given (ltN 0 m)
    (given (either (eqN k 1) (eqN k 2)) (iffP (tricky m k) (ltN 1 m)))))

def ThreeLaw : Prop :=
  allN (fun m => given (ltN 0 m) (iffP (tricky m 3) (tiny m)))

def FactorLaw : Prop :=
  allN (fun m => allN (fun k => given (ltN 0 m) (given (leN 4 k)
    (iffP (tricky m k) (special m)))))

def HalfLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun n =>
    given (ltN 0 m) (given (divides 2 m) (given (ltN 0 k)
      (iffP (voice m k (halfMove m k) n) (eqN (value 2 (rest k) n) 0)))))))

def LongestLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun t =>
    given (ltN 0 m) (given (divides 2 m) (given (ltN 0 k)
      (iffP (someN (fun n => run m k (halfMove m k) n t)) (leN t (rest k))))))))

def OddLaw : Prop :=
  allN (fun m => allN (fun n => given (ltN 0 m) (given (divides 2 m)
    (iffP (voice m 17 (halfMove m 17) n) (eqN (remainder n 2) 1)))))

def ExampleLaw : Prop :=
  both (eqN (round 42 17) (timesN 42 1008))
    (both (run 42 17 1568 0 16) (deny (voice 42 17 1568 16)))

def ControlLaw : Prop :=
  both (tricky 4 3) (both (deny (tricky 4 4))
    (both (tricky 12 5) (deny (tricky 36 5))))

def sufficesAt : Nat → Nat → Nat → Prop :=
  fun m k w => allN (fun n => allN (fun d => given (run m k d n w) (tail m k d n)))

def CompareLaw : Prop :=
  allN (fun w => both (iffP (sufficesAt 12 5 w) (leN 5 w))
    (iffP (sufficesAt 36 5 w) (leN 4 w)))

theorem reading_law : ReadingLaw := by
  exact fun _ _ _ _ => Iff.rfl

theorem column_law : ColumnLaw := by
  exact run_iff

theorem product_law : ProductLaw := by
  exact LastStep.factors

theorem turn_law : TurnLaw := by
  exact fun m k d n => ⟨window m k d n,exact_tail m k d n⟩

theorem least_law : LeastLaw := by
  intro m k n p
  have t := Window.Periods.least p k n
  exact ⟨t.1,fun _ a => t.2 a⟩

theorem uniform_law : UniformLaw := by
  exact LastStep.uniform

theorem last_law : LastLaw := by
  intro m k n d p h
  exact LastStep.first_miss p h

theorem tail_law : TailLaw := by
  exact LastStep.late

theorem small_law : SmallLaw := by
  exact LastStep.first_two

theorem three_law : ThreeLaw := by
  exact ThirdColumn.iff_three

theorem factor_law : FactorLaw := by
  intro m k _ h
  exact LastStep.iff_last m k h

theorem half_law : HalfLaw := by
  exact HalfTurn.detects

theorem longest_law : LongestLaw := by
  exact HalfTurn.longest

theorem odd_law : OddLaw := by
  exact HalfTurn.seventeen

theorem example_law : ExampleLaw := by
  refine ⟨?_,LastStep.worked⟩
  unfold eqN round timesN
  decide +kernel

theorem control_law : ControlLaw := by
  change LastStep.sharp 4 3 ∧ ¬ LastStep.sharp 4 4 ∧ LastStep.sharp 12 5 ∧ ¬ LastStep.sharp 36 5
  rw [LastStep.iff_last 4 4 (by decide),LastStep.iff_last 12 5 (by decide),
      LastStep.iff_last 36 5 (by decide)]
  exact ⟨LastStep.exception,by unfold LastStep.special LastStep.once;decide⟩
theorem compare_law : CompareLaw := by
  intro w
  obtain ⟨has,no⟩ := control_law.2.2
  change LastStep.sharp 12 5 at has
  change ¬LastStep.sharp 36 5 at no
  unfold iffP leN both
  constructor
  · constructor
    · intro test
      by_contra! bad
      obtain ⟨n,d,g,f⟩ := has
      exact f (test n d (fun i l => g i (by unfold ltN at l;omega)))
    · intro l
      exact (LastStep.uniform 5 w).mpr l 12
  · constructor
    · intro test
      by_contra! bad
      have table : ∀ i : Fin 3, (along (12+i.val+16) 5).2%36=(along (12+i.val) 5).2%36 :=
        by decide +kernel
      have run3 : run 36 5 16 12 w := by
        intro i l
        unfold ltN at l
        have h := table ⟨i,by omega⟩
        rw [along_exact,along_exact] at h
        exact h
      have h : (along 31 5).2%36=(along 15 5).2%36 := by
        rw [along_exact,along_exact]
        exact test 12 16 run3 15 (show 12≤15 by decide)
      exact absurd h (by decide +kernel)
    · intro l n d test
      have h : Run 36 5 d n (5-1) := fun i p => test i (show i<w by omega)
      show Tail 36 5 d n
      by_contra miss
      exact no ⟨n,d,h,miss⟩

end FinalReading
