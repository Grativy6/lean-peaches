import FourQuestions
open Window.K Window.Warning

namespace LastThree
def allN (p : Nat → Prop) := ∀ n,p n
def allZ (p : Int → Prop) := ∀ z,p z
def allF (p : (Nat → Nat) → Prop) := ∀ f,p f
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def given (p q : Prop) := p → q
def deny (p : Prop) := ¬p
def iffP (p q : Prop) := p ↔ q
def eqN (i j : Nat) := i=j
def leN (i j : Nat) := i≤j
def plus (i j : Nat) := i+j
def times (i j : Nat) := i*j
def scaled (q : Int) (m e : Nat) := q=(m:Int)*2^e
def four (x : Int) := Four.f x
def six (x : Int) := Six.f x
def eight (x : Int) := Eight.f x
def warning := Extra
def power := NineLimits.full
def listedHere := Window.Warning.listed
def tail := NineLimits.tailCase
def gate := NineLimits.gate
def hit := FourQuestions.hit
def bottom := FourQuestions.low
def raised := FourQuestions.up
def key := FourQuestions.key
def row := FourQuestions.row
def limit := FourQuestions.limit
def cheap := FourQuestions.enough

def PowerLaw : Prop :=
  allN (fun n => allN (fun k => iffP (warning n k) (power n k)))

def PriceLaw : Prop :=
  allN (fun d => both (iffP (gate 4 26 d) (leN 8 d))
    (both (iffP (gate 6 72 d) (leN 19 d)) (iffP (gate 8 101 d) (leN 18 d))))

def QuarticLaw : Prop :=
  allZ (fun z => allN (fun e => given (leN 29 e) (deny (scaled (four z) 3 e))))

def SexticLaw : Prop :=
  allZ (fun z => allN (fun e => given (leN 76 e) (deny (scaled (six z) 45 e))))

def OcticLaw : Prop :=
  allZ (fun z => allN (fun e => given (leN 108 e) (deny (scaled (eight z) 315 e))))

def TailLaw : Prop :=
  allN (fun n => allN (fun k => deny (tail n k)))

def WholeLaw : Prop :=
  allN (fun n => allN (fun k => given (leN k 9) (iffP (warning n k) (listedHere n k))))

def OriginalLaw : Prop :=
  allN (fun n => allN (fun k => given (leN 2 k) (given (leN k 9)
    (iffP (warning n k) (either (eqN n (plus (times 2 k) 1))
      (either (both (eqN k 2) (eqN n 90)) (both (eqN k 3) (eqN n 23))))))))

def ReadLaw : Prop :=
  allN (fun n => allN (fun k => given (hit n k) (both (eqN (key (bottom n)) k)
    (both (eqN (row (raised n)) n) (eqN (limit (raised n)) k)))))

def PairLaw : Prop :=
  both (hit 7 3) (both (hit 23 3) (both (deny (eqN 7 23)) (eqN (bottom 7) (bottom 23))))

def LowerLaw : Prop :=
  allN (fun i => allF (fun f => deny (cheap i f)))

theorem power_law : PowerLaw := by
  exact Window.Warning.power_iff

theorem price_law : PriceLaw := by
  exact NineLimits.price_law

theorem quartic_law : QuarticLaw := by
  exact Four.high_impossible

theorem sextic_law : SexticLaw := by
  exact Six.high_impossible

theorem octic_law : OcticLaw := by
  exact Eight.high_impossible

theorem tail_law : TailLaw := by
  exact NineLimits.no_tail

theorem whole_law : WholeLaw := by
  exact NineLimits.complete_map

theorem original_law : OriginalLaw := by
  exact Window.Warning.halfway_exceptions

theorem read_law : ReadLaw := by
  exact FourQuestions.recover

theorem pair_law : PairLaw := by
  exact FourQuestions.shorter

theorem lower_law : LowerLaw := by
  exact FourQuestions.lower

theorem sum_version (n k : ℕ) (small : k≤9) :
    (k<n ∧ ∃ b : ℕ, (∑ i ∈ Finset.range (k+1), n.choose i)=2^b) ↔ listed n k := by
  exact Window.Warning.binomial_map n k small

theorem sender (n k : ℕ) (small : k≤9) :
    ¬Adequate n k true (width (size n k false)) ↔ warning n k := by
  exact NineLimits.sender n k small

end LastThree
