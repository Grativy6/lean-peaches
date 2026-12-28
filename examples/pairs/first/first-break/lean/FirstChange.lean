import SlotBudget
noncomputable section
namespace FirstChange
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
def negP (p : Prop) := ¬p
def divides (x y : Nat) := x∣y
def prime := Nat.Prime
def value (n : Nat) (xs : Names) := (xs.map (Nat.choose n)).foldr Nat.gcd 0
def cost := PrimeWorkshop.Growth.price
abbrev Plan := Nat → Names
abbrev Fees := Nat → Nat
abbrev Batch := List Names
def someP (p : Plan → Prop) := ∃ f,p f
def allF (p : Fees → Prop) := ∀ f,p f
def someB (p : Batch → Prop) := ∃ w,p w
def allB (p : Batch → Prop) := ∀ w,p w
def panels := @List.length Names
def has (xs : Names) (w : Batch) := xs ∈ w
def nilB : Batch := []
def consB (xs : Names) (w : Batch) := xs :: w

def inside : Nat → Nat → Prop :=
  fun n i => both (ltN 0 i) (ltN i n)

def valid : Nat → Nat → Names → Prop :=
  fun n k xs => both (leN (len xs) k)
    (allN (fun i => given (containsN i xs) (inside n i)))

def serves : Nat → Nat → Names → Prop :=
  fun n k ds => allL (fun xs => given (valid n k xs) (given (neN (value n xs) 1)
    (someN (fun p => both (containsN p ds) (both (prime p) (divides p (value n xs)))))))

def minimum : Nat → Nat → Names → Prop :=
  fun n k ds => both (nodup ds) (both (serves n k ds)
    (allL (fun es => given (nodup es) (given (serves n k es) (leN (len ds) (len es))))))

def subset : Names → Names → Prop :=
  fun xs ys => allN (fun i => given (containsN i xs) (containsN i ys))

def growing : Plan → Prop :=
  fun f => allN (fun i => allN (fun j => given (leN i j) (subset (f i) (f j))))

def chain : Nat → Prop :=
  fun n => someP (fun f => both (growing f) (allN (fun k => minimum n k (f k))))

def allowed : Fees → Prop :=
  fun b => someP (fun f => both (growing f) (allN (fun k =>
    both (both (nodup (f k)) (serves 820 k (f k))) (leN (len (f k)) (b k)))))

def core : Names :=
  consN 2 (consN 5 (consN 7 (consN 41 (consN 43 nilN))))

def four : Names :=
  consN 269 (consN 271 (consN 809 (consN 811 nilN)))

def lesson : Names → Prop :=
  fun xs => both (valid 820 3 xs) (both (neN (value 820 xs) 1)
    (allN (fun p => given (containsN p core) (negP (divides p (value 820 xs))))))

def reveals : Batch → Prop :=
  fun w => allN (fun p => given (prime p)
    (iffP (allL (fun xs => given (has xs w) (divides p (value 820 xs)))) (containsN p four)))

def uses : Batch → Names → Prop :=
  fun w ys => allN (fun i => iffP (containsN i ys)
    (someL (fun xs => both (has xs w) (containsN i xs))))

def teaches : Batch → Names → Prop :=
  fun w ys => both (allL (fun xs => given (has xs w) (lesson xs)))
    (both (reveals w) (uses w ys))

def possible : Nat → Nat → Prop :=
  fun e u => someB (fun w => someL (fun ys =>
    both (leN (panels w) e) (both (leN (len ys) u) (teaches w ys))))

def smallBatch : Batch :=
  consB (consN 410 (consN 260 (consN 15 nilN)))
    (consB (consN 328 (consN 260 (consN 15 nilN)))
    (consB (consN 82 (consN 20 (consN 344 nilN))) nilB))

def wide : Names :=
  consN 15 (consN 20 (consN 82 (consN 260 (consN 328 (consN 344 (consN 410 nilN))))))

def smallStock : Names :=
  consN 15 (consN 41 (consN 82 (consN 164 (consN 260 (consN 410 nilN)))))

def longer : Batch :=
  consB (consN 15 (consN 260 (consN 41 nilN)))
    (consB (consN 15 (consN 260 (consN 82 nilN)))
    (consB (consN 15 (consN 260 (consN 164 nilN)))
    (consB (consN 15 (consN 260 (consN 410 nilN))) nilB)))

def FirstLaw : Prop :=
  both (both (leN 2 820) (negP (chain 820)))
    (allN (fun n => given (leN 2 n) (given (negP (chain n)) (leN 820 n))))

def EarlierLaw : Prop :=
  allN (fun n => given (leN 2 n) (given (ltN n 820) (
    chain n)))

def TableLaw : Prop :=
  allN (fun k =>
    both (eqN (cost 0) 1) (both (eqN (cost 1) 2) (both (eqN (cost 2) 4)
    (both (eqN (cost 3) 6) (both (eqN (cost 4) 9) (both (eqN (cost 5) 11)
    (eqN (cost (addN 6 k)) 12)))))))

def PriceLaw : Prop :=
  allN (fun k =>
    someL (fun ds => both (minimum 820 k ds) (eqN (len ds) (cost k))))

def ObstructionLaw : Prop :=
  allL (fun xs => allL (fun ys => given (serves 820 3 xs) (
    given (serves 820 4 ys) (given (subset xs ys) (
    either (leN 7 (len xs)) (leN 10 (len ys)))))))

def RepairLaw : Prop :=
  allF (fun b =>
    iffP (allowed b) (both (allN (fun k => leN (cost k) (b k)))
    (either (leN 7 (b 3)) (leN 10 (b 4)))))

def CandidatesLaw : Prop :=
  allN (fun p =>
    iffP (both (prime p) (serves 820 3 (consN p core))) (containsN p four))

def ShortLaw : Prop :=
  teaches smallBatch wide

def NarrowLaw : Prop :=
  teaches longer smallStock

def BillsLaw : Prop :=
  allB (fun w => allL (fun ys => given (teaches w ys) (
    both (leN 3 (panels w)) (both (leN 6 (len ys))
    (either (leN 4 (panels w)) (leN 7 (len ys)))))))

def FrontierLaw : Prop :=
  allN (fun e => allN (fun u =>
    iffP (possible e u) (both (leN 3 e) (both (leN 6 u)
    (either (leN 4 e) (leN 7 u))))))

theorem first_law : FirstLaw := by
  obtain ⟨⟨h,a⟩,b⟩ := PrimeWorkshop.Frontier.first_break
  exact ⟨⟨h,fun c => a ((Changes.formal 820).mp c)⟩,fun n e c =>
    b (a:=n) ⟨e,fun H => c ((Changes.formal n).mpr H)⟩⟩

theorem earlier_law : EarlierLaw := by
  intro n a b
  exact (Changes.formal n).mpr (PrimeWorkshop.Frontier.before820 a b)

theorem table_law : TableLaw := by
  intro k
  change cost 0=1 ∧ cost 1=2 ∧ cost 2=4 ∧ cost 3=6 ∧ cost 4=9 ∧ cost 5=11 ∧ cost (6+k)=12
  rw [Nat.add_comm 6 k]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem price_law : PriceLaw := by
  intro k
  exact Changes.price k

theorem obstruction_law : ObstructionLaw := by
  intro xs ys a b h
  have u := (PrimeWorkshop.Frontier.same_question ..).mp (Changes.convertRoster.mp a)
  have v := (PrimeWorkshop.Frontier.same_question ..).mp (Changes.convertRoster.mp b)
  change 7 ≤ xs.length ∨ 10 ≤ ys.length
  by_contra! z
  have small := xs.toFinset_card_le
  have slim := ys.toFinset_card_le
  apply PrimeWorkshop.Growth.no_inclusion u (by omega) v (by omega)
  exact fun i hi => List.mem_toFinset.mpr (h i (List.mem_toFinset.mp hi))

theorem repair_law : RepairLaw := by
  intro b
  exact Changes.schedule b

theorem candidates_law : CandidatesLaw := by
  intro p
  change (p.Prime ∧ Changes.passes 820 3 (p :: ColumnPrice.core)) ↔ p ∈ ColumnPrice.four
  rw [Changes.convertRoster,List.toFinset_cons]
  exact ColumnPrice.candidates p

theorem short_law : ShortLaw := by
  exact ColumnPrice.first

theorem narrow_law : NarrowLaw := by
  exact ColumnPrice.second

theorem bills_law : BillsLaw := by
  intro w ys h
  exact ColumnPrice.prices h

theorem frontier_law : FrontierLaw := by
  exact ColumnPrice.optimum

end FirstChange
