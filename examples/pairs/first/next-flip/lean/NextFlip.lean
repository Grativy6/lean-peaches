import NextStart

namespace NextFlip
open Window.K Window.Warning Window.Samples
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def allN (p : ℕ → Prop) := ∀ n, p n
def someN (p : ℕ → Prop) := ∃ n, p n
def both (p q : Prop) := p ∧ q
def given (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def deny (p : Prop) := ¬p
def eqN (a b : ℕ) := a=b
def leN (a b : ℕ) := a≤b
def ltN (a b : ℕ) := a<b
def addN (a b : ℕ) := a+b
def subN (a b : ℕ) := a-b
def pow (a : ℕ) := 2^a
def level (k : ℕ) := k.log2-1
def block (m : ℕ) := 2^(m+1)
def gap (m a : ℕ) := stride (m+1) a
def step (m a u : ℕ) := gap m a * (2*u+1)
def widthAt (a : ℕ) := 2*a+2
def phase (t : ℕ) := t%4
def digit := FlipDigits.digit
def roundUp := NextStart.above
def waitFor := NextStart.offset
def fits (k n q t b : ℕ) :=
  forecast k n q t ≡ ways (n+q*t) k [MOD 2^b]
def natural (k n q t b : ℕ) :=
  forecast k n q t % 2^b = ways (n+q*t) k % 2^b
def straightAt (k n q t : ℕ) := forecast k n q t=ways (n+q*t) k
def corrected (m a k n t q : ℕ) :=
  forecast k n q t + 2^(2*a+2)*(t/2)*ShiftError.marker m k n ≡ ways (n+q*t) k [MOD 2^(2*a+3)]
def pairAt (k n q t d x y : ℕ) :=
  forecast k n q t % 2^d = x ∧ ways (n+q*t) k % 2^d=y

def valid : Nat → Nat → Prop :=
  fun m k => both (leN (block m) k) (ltN k (addN (block m) (block m)))

def contains : Nat → Nat → Prop :=
  fun x r => allN (fun j => leN (digit r j) (digit x j))

def active : Nat → Prop :=
  fun t => leN 2 (phase t)

def keyAt : Nat → Nat → Nat → Prop :=
  fun m k n => contains (subN (addN n (pow m)) 1) (subN k (block m))

def uniform : Nat → Nat → Nat → Nat → Prop :=
  fun k q b s => allN (fun n => given (leN s n) (allN (fun t => fits k n q t b)))

def miss : Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
  fun m a k n t u => deny (fits k n (step m a u) t (addN (widthAt a) 1))

def within : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
  fun m a k t u s w => allN (fun n => given (leN s n)
    (someN (fun j => both (leN j w) (miss m a k (addN n j) t u))))

def LevelLaw : Prop :=
  allN (fun k => given (leN 2 k) (valid (level k) k))

def NaturalLaw : Prop :=
  allN (fun k => allN (fun n => allN (fun q => allN (fun t => allN (fun b =>
    iffP (fits k n q t b) (natural k n q t b))))))

def PrecisionLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun k => allN (fun b => allN (fun s =>
    given (valid m k) (iffP (uniform k (gap m a) b s) (leN b (widthAt a))))))))

def OddLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun k => allN (fun b => allN (fun s => allN (fun u =>
    given (valid m k) (iffP (uniform k (step m a u) b s) (leN b (widthAt a)))))))))

def StraightLaw : Prop :=
  allN (fun n => allN (fun q => allN (fun t => both (straightAt 1 n q t) (straightAt 0 n q t))))

def RepairLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun k => allN (fun n => allN (fun t => allN (fun u =>
    given (valid m k) (corrected m a k n t (step m a u))))))))

def DigitsLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun k => allN (fun n => allN (fun t => allN (fun u =>
    given (valid m k) (iffP (miss m a k n t u) (both (active t) (keyAt m k n)))))))))

def PowerLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun n => allN (fun t => allN (fun u =>
    iffP (miss m a (block m) n t u) (active t))))))

def WindowLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun k => allN (fun t => allN (fun u =>
    allN (fun s => allN (fun w => given (valid m k) (iffP (within m a k t u s w)
      (both (active t) (leN (subN k (block m)) w))))))))))

def RoundLaw : Prop :=
  allN (fun b => allN (fun x => allN (fun r => given (ltN r (pow b))
    (both (leN x (roundUp b x r)) (both (contains (roundUp b x r) r)
      (allN (fun z => given (leN x z) (given (contains z r) (leN (roundUp b x r) z)))))))))

def FirstLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun k => allN (fun n => allN (fun t => allN (fun u =>
    given (valid m k) (given (active t)
      (both (leN (waitFor m k n) (subN k (block m)))
       (both (miss m a k (addN n (waitFor m k n)) t u)
        (allN (fun j => given (ltN j (waitFor m k n)) (deny (miss m a k (addN n j) t u)))))))))))))

def PairLaw : Prop :=
  both (pairAt 16 17 128 2 8 239 239) (pairAt 16 17 128 2 9 495 239)

def DelayLaw : Prop :=
  both (eqN (waitFor 2 14 21) 6)
    (both (pairAt 14 21 64 2 9 144 144)
     (both (pairAt 14 27 64 2 9 348 92) (pairAt 14 27 64 4 9 508 508)))

theorem level_law : LevelLaw := by
  intro k low
  unfold leN at low
  have p : k ≠ 0 := by omega
  have one : 1≤k.log2 := (Nat.le_log2 p).mpr low
  unfold valid both leN ltN level block addN
  rw [Nat.sub_add_cancel one,← two_mul, ←pow_succ']
  exact ⟨(Nat.le_log2 p).mp (Nat.le_refl _),Nat.lt_log2_self⟩

theorem natural_law : NaturalLaw := by
  exact fun _ _ _ _ _ => Iff.rfl

theorem upper {m k : ℕ} (h : valid m k) : k<2*2^(m+1) := by
  rw [two_mul]
  exact h.2

theorem precision_law : PrecisionLaw := by
  intro m a k b s h
  exact exact_precision m a k b s h.1 (upper h)

theorem odd_law : OddLaw := by
  intro m a k b s u h
  exact ShiftError.exact_odd m a k b s u h.1 (upper h)

theorem straight_law : StraightLaw := by
  exact straight

theorem repair_law : RepairLaw := by
  intro m a k n t u h
  exact ShiftError.odd_stride m a k n t u h.1 (upper h)

theorem digits_law : DigitsLaw := by
  intro m a k n t u h
  exact FlipDigits.flips m a k n t u h.1 (upper h)

theorem power_law : PowerLaw := by
  intro m a n t u
  have p : 0<block m := Nat.two_pow_pos _
  have h := digits_law m a (block m) n t u ⟨le_rfl,Nat.lt_add_of_pos_right p⟩
  exact h.trans (and_iff_left (by simp [keyAt,subN,contains,allN,digit,FlipDigits.digit,leN]))

theorem window_law : WindowLaw := by
  intro m a k t u s w h
  exact ShiftError.exact_window m a k t u s w h.1 (upper h)

theorem round_law : RoundLaw := by
  exact NextStart.least

theorem first_law : FirstLaw := by
  intro m a k n t u h active
  obtain ⟨lo,bad,ok⟩ := NextStart.earliest m a k n t u h.1 (upper h) active
  exact ⟨lo,bad,fun j l ne => ne (ok j l)⟩

-- Evaluate the old Pascal counts by the proved running product.
theorem read_count (n k : ℕ) : ways n k = (along n k).2 := by rw [along_exact]

theorem pair_law : PairLaw := by
  simp only [PairLaw,both,pairAt,forecast,Window.Samples.slope,read_count]
  decide +kernel

theorem delay_law : DelayLaw := by
  simp only [DelayLaw,both,eqN,pairAt,forecast,Window.Samples.slope,read_count]
  decide +kernel
end NextFlip
