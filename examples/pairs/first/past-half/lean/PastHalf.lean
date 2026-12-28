import FinalBand
namespace PastHalf
open Window.K Window.Warning Window.Center
def allN (p : Nat → Prop) := ∀ n,p n
def someN (p : Nat → Prop) := ∃ n,p n
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬p
def iffP (p q : Prop) := p ↔ q
def eqN (a b : Nat) := a=b
def diff (a b : Nat) := a≠b
def leN (a b : Nat) := a≤b
def ltN (a b : Nat) := a<b
def addN (a b : Nat) := a+b
def subN (a b : Nat) := a-b
def times (a b : Nat) := a*b
def divides (a b : Nat) := a ∣ b
def power (a b : Nat) := a^b
def cut (a b : Nat) := a/b
def bigger (a b : Nat) := max a b
def next (x : Nat) := x+1
def count := Window.K.ways
def bin := Nat.choose
def span := Window.Center.middle
def warning := Window.Warning.Extra
def visible := Beyond.visible
def safeCompare := Beyond.quiet
def tailValue (n k w u v : Nat) := count n k%2^w=2^u+2^v

def halfwayRow : Nat → Nat :=
  fun k => addN (times 2 k) 1

def forward : Nat → Nat → Nat :=
  fun a d => addN (times 2 a) d

def firstLine : Nat → Nat :=
  fun k => addN (addN (times 3 k) 13) (cut (addN k 14) 18)

def extra : Nat → Nat :=
  fun k => bigger (cut (addN k 14) 18) (cut (subN k 202) 14)

def endRow : Nat → Nat :=
  fun k => addN (addN (times 3 k) 13) (extra k)

def isPower : Nat → Prop :=
  fun x => someN (fun b => eqN x (power 2 b))

def eventAt : Nat → Nat → Prop :=
  fun n k => both (ltN k n) (isPower (count n k))

def reads : Nat → Prop :=
  fun w => allN (fun k => allN (fun n => given (leN 2 k) (given (ltN k 958)
    (given (ltN (halfwayRow k) n) (given (leN n (firstLine k)) (visible w (count n k)))))))

def allowed : Nat → Prop :=
  fun c => allN (fun k => allN (fun n => given (leN 2 k)
    (given (leN (times 18 n) (addN (times 55 k) c)) (iffP (warning n k) (eqN n (halfwayRow k))))))

def affine : Nat → Prop :=
  fun b => allN (fun k => allN (fun n => given (leN 2 k)
    (given (leN n (addN (addN (times 3 k) b) (extra k))) (iffP (eventAt n k) (eqN n (halfwayRow k))))))

def PowerLaw : Prop :=
  allN (fun n => allN (fun k =>
    iffP (warning n k) (eventAt n k)))

def OriginalLaw : Prop :=
  allN (fun k => allN (fun n => given (ltN 0 k) (
    given (leN n (times 3 (next k))) (
    iffP (warning n k) (eqN n (halfwayRow k))))))

def HalfLaw : Prop :=
  allN (fun k => allN (fun d =>
    eqN (addN (times 2 (count (forward (next k) d) k)) (span (next k) d)) (power 2 (forward (next k) d))))

def DivisorLaw : Prop :=
  allN (fun n => allN (fun a => allN (fun e =>
    allN (fun t => given (both (ltN 0 a) (leN a n)) (given (ltN 0 t) (
    given (divides (power 2 e) (times (bin n a) t)) (
    leN (power 2 e) (times n t))))))))

def CommonLaw : Prop :=
  allN (fun t =>
    someN (fun b => both (ltN 0 b) (both
      (allN (fun i => given (leN i t) (divides (bin t i) b)))
      (leN (times (next t) b) (power 4 t)))))

def ObstructionLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun e =>
    given (ltN 0 a) (given (divides (power 2 e) (span a d)) (
    leN (power 2 e) (times (forward a d) (times (power 2 (next d)) (bin (addN a d) (cut d 2)))))))))

def CountLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun k =>
    given (eqN a (next k)) (given (eventAt (forward a d) k) (
    leN (count (forward a d) k) (times (forward a d) (times (power 2 d) (bin (addN a d) (cut d 2)))))))))

def ReachLaw : Prop :=
  allN (fun a => allN (fun u => given (leN (times 5 u) a) (
    leN (times (power 16 u) (bin (times 3 a) a)) (times (power 11 u) (bin (addN (times 3 a) u) a)))))

def CompareLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun u =>
    allN (fun k => given (eqN a (next k)) (given (leN (times 5 u) a) (
    given (leN d (addN a u)) (given (eventAt (forward a d) k) (
    leN (times (power 16 u) (bin (times 3 a) a))
      (times (times (times (times 16 a) (power 11 u)) (power 2 (addN a u)))
        (bin (forward a u) (cut d 2)))))))))))

def TiltLaw : Prop :=
  allN (fun a => allN (fun u => allN (fun t =>
    given (leN (times 2 t) (addN a u)) (
    leN (times (times (power (bin (forward a u) t) 2) (power 27 a)) (power 3 u))
      (times (power 256 a) (power 16 u))))))

def SeedLaw : Prop :=
  safeCompare 959 64

def GlideLaw : Prop :=
  allN (fun a => allN (fun i => given (leN (addN 959 (times 14 i)) a) (
    safeCompare a (addN 64 i))))

def BanLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun u =>
    allN (fun k => given (eqN a (next k)) (given (leN (times 5 u) a) (
    given (leN d (addN a u)) (given (safeCompare a u) (
    deny (eventAt (forward a d) k)))))))))

def LargeLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 958 k) (
    given (ltN (halfwayRow k) n) (given (leN n (endRow k)) (
    deny (eventAt n k))))))

def WitnessLaw : Prop :=
  tailValue 1239 503 30 29 18

def SmallLaw : Prop :=
  allN (fun w => given (ltN w 30) (
    deny (visible w (count 1239 503))))

def PrecisionLaw : Prop :=
  both (reads 30) (allN (fun w => given (reads w) (leN 30 w)))

def GeometryLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 2 k) (
    iffP (leN n (endRow k))
      (either (leN (times 18 n) (addN (times 55 k) 248)) (leN (addN (times 14 n) 20) (times 43 k))))))

def FullLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 2 k) (
    given (leN n (endRow k)) (
    iffP (warning n k) (eqN n (halfwayRow k))))))

def AllCountsLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 2 k) (
    given (leN n (endRow k)) (
    iffP (isPower (count n k)) (either (leN n k) (eqN n (halfwayRow k)))))))

def PriceLaw : Prop :=
  allN (fun b =>
    iffP (affine b) (leN b 13))

def SlopeLaw : Prop :=
  allN (fun c =>
    iffP (allowed c) (leN c 248))

def LaterLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 2 k) (
    given (warning n k) (given (diff n (halfwayRow k)) (
    both (ltN (addN (times 55 k) 248) (times 18 n)) (ltN (times 43 k) (addN (times 14 n) 20)))))))

def ExamplesLaw : Prop :=
  both (warning 7 1) (warning 23 3)

theorem power_law : PowerLaw := by
  exact power_iff

theorem original_law : OriginalLaw := by
  exact band_iff

theorem half_law : HalfLaw := by
  exact center_identity

theorem divisor_law : DivisorLaw := by
  intro n a e t h u dvd
  exact two_bound n a e t (by have := h.1;have := h.2;unfold leN ltN at *;omega) h.2 u dvd

theorem common_law : CommonLaw := by
  exact common_row

theorem obstruction_law : ObstructionLaw := by
  exact half_obstruction

theorem count_law : CountLaw := by
  intro a d k e hit
  exact count_bound a d k e ((power_iff _ _).mpr hit)

theorem reach_law : ReachLaw := by
  exact Beyond.rightward

theorem compare_law : CompareLaw := by
  intro a d u k eq room h hit
  exact Beyond.compare a d u k eq room h ((power_iff _ _).mpr hit)

theorem tilt_law : TiltLaw := by
  exact Beyond.tilt

theorem seed_law : SeedLaw := by
  exact Beyond.seed

theorem glide_law : GlideLaw := by
  exact Beyond.glide

theorem ban_law : BanLaw := by
  intro a d u k e room h q hit
  exact Beyond.barred a d u k e room h q ((power_iff _ _).mpr hit)

theorem large_law : LargeLaw := by
  intro k n h g e t
  exact Beyond.large h g e ((power_iff _ _).mpr t)

theorem witness_law : WitnessLaw := by
  have wrap (n k w u v : Nat) : Window.K.ways n k % 2^w = 2^u + 2^v → tailValue n k w u v :=
    fun h => h
  exact wrap 1239 503 30 29 18 Beyond.reading

theorem small_law : SmallLaw := by
  exact Beyond.witness

theorem precision_law : PrecisionLaw := by
  exact Beyond.optimal

theorem geometry_law : GeometryLaw := by
  exact Beyond.geometry

theorem full_law : FullLaw := by
  intro k n h e
  exact Beyond.full h e

theorem all_counts_law : AllCountsLaw := by
  intro k n h e
  exact Beyond.all_counts h e

theorem price_law : PriceLaw := by
  intro b
  change affine b ↔ b ≤ 13
  rw [←Beyond.price]
  constructor
  · intro test k n h upper
    exact (power_iff n k).trans (test k n h upper)
  · intro test k n h upper
    exact (power_iff n k).symm.trans (test k n h upper)

theorem slope_law : SlopeLaw := by
  exact Beyond.line

theorem later_law : LaterLaw := by
  intro k n h hit ne
  exact Beyond.later h hit ne

theorem examples_law : ExamplesLaw := by
  exact ⟨first_possible_is_real,(three_iff 23).mpr (.inr rfl)⟩

end PastHalf
