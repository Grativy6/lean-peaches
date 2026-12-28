import ThreeGates
import SevenSpacing
import SevenLamps

namespace NineLimits
open Window.K Window.Warning
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def allN (p : ℕ → Prop) := ∀ n, p n
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def given (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def deny (p : Prop) := ¬p
def eqN (x y : ℕ) := x=y
def leN (x y : ℕ) := x≤y
def widthCost := Extra
def full (n k : ℕ) := k<n ∧ ∃ b, ways n k = 2^b
def oneRow (n : ℕ) := ∃ b : ℕ, 2 ≤ b ∧ n+1=2^b
def expected := Window.Warning.listed
def later := ThreeGates.Later
def zeros := ThreeGates.Zeros
def reaches (k c n : ℕ) := 2^c ≤ ways n k
def base (k : ℕ) := 2*k
def high (k c n : ℕ) := later k n ∧ ∃ b : ℕ, c ≤ b ∧ ways n k = 2^b
def thirdSame (t m : ℕ) := (Window.Seven.seq (t+3*m)).2 = (Window.Seven.seq t).2
def thirdDepth (t m d : ℕ) := (7:ℤ)^d ∣ SevenSpacing.delta t m
def jumpDepth (m d : ℕ) := (7:ℤ)^d ∣ m
def n7941 : Nat := 7941
def n11939 : Nat := 11939

def gate : Nat → Nat → Nat → Prop :=
  fun k c d => allN (fun n => given (later k n) (given (zeros k d n) (reaches k c n)))

def firstAt : Nat → Nat → Nat → Prop :=
  fun k d b => both (later k b) (both (zeros k d b)
    (allN (fun n => given (later k n) (given (zeros k d n) (leN b n)))))

def cheap : Nat → Nat → Nat → Nat → Prop :=
  fun k c d b => both (later k b) (both (zeros k d b) (deny (reaches k c b)))

def tailCase : Nat → Nat → Prop :=
  fun n k => either (both (eqN k 4) (high k 26 n))
    (either (both (eqN k 6) (high k 72 n)) (both (eqN k 8) (high k 101 n)))

def PowerLaw : Prop :=
  allN (fun n => allN (fun k => iffP (widthCost n k) (full n k)))

def BoundaryLaw : Prop :=
  allN (fun n => both (iffP (widthCost n 0) (leN 1 n)) (iffP (widthCost n 1) (oneRow n)))

def ExceptionalLaw : Prop :=
  allN (fun n => both
    (iffP (widthCost n 2) (either (eqN n 5) (eqN n 90)))
    (iffP (widthCost n 3) (either (eqN n 7) (eqN n 23))))

def OddLaw : Prop :=
  allN (fun n => both (iffP (widthCost n 5) (eqN n 11))
    (both (iffP (widthCost n 7) (eqN n 15)) (iffP (widthCost n 9) (eqN n 19))))

def SpacingLaw : Prop :=
  allN (fun t => allN (fun m => allN (fun d =>
    iffP (thirdDepth t m d) (jumpDepth m d))))

def ReturnLaw : Prop :=
  allN (fun t => allN (fun m => iffP (thirdSame t m) (eqN m 0)))

def FirstLaw : Prop :=
  both (firstAt 4 8 483) (both (firstAt 6 12 1829) (firstAt 8 16 n7941))

def PriceLaw : Prop :=
  allN (fun d => both (iffP (gate 4 26 d) (leN 8 d))
    (both (iffP (gate 6 72 d) (leN 19 d)) (iffP (gate 8 101 d) (leN 18 d))))

def CheapLaw : Prop :=
  both (cheap 4 26 7 82) (both (cheap 6 72 18 n11939) (cheap 8 101 17 n7941))

def RelayLaw : Prop :=
  allN (fun k => allN (fun d => allN (fun c => given (leN 1 k)
    (given (gate k d (base k)) (given (gate k c d)
      (allN (fun n => given (later k n) (given (widthCost n k) (reaches k c n)))))))))

def StartLaw : Prop :=
  both (gate 6 19 12) (gate 8 18 16)

def MapLaw : Prop :=
  allN (fun n => allN (fun k => given (leN k 9)
    (iffP (widthCost n k) (either (expected n k) (tailCase n k)))))

def ObstructionLaw : Prop :=
  allN (fun n => allN (fun k => given (leN k 9)
    (iffP (iffP (widthCost n k) (expected n k)) (deny (tailCase n k)))))

theorem power_law : PowerLaw := by
  exact power_iff

theorem boundary_law : BoundaryLaw := by
  exact fun n => ⟨zero_iff n,one_iff n⟩

theorem exceptional_law : ExceptionalLaw := by
  exact fun n => ⟨two_iff n,three_iff n⟩

theorem odd_law : OddLaw := by
  exact SevenLamps.odd_law

theorem spacing_law : SpacingLaw := by
  exact SevenSpacing.sameDepth

theorem return_law : ReturnLaw := by
  intro t m
  constructor
  · intro h
    unfold eqN
    by_contra ne
    exact SevenSpacing.noRepeat t m (by omega) h
  · rintro rfl
    simp [thirdSame]

theorem first_law : FirstLaw := by
  unfold FirstLaw n7941
  have h4 := quartic 483
  have h6 := sextic 1829
  have h8 := octic 7941
  rw [show Four.f ((483:ℕ):ℤ) = 24*2258373888 by decide] at h4
  rw [show Six.f ((1829:ℕ):ℤ) = 720*51738590026018816 by decide] at h6
  rw [show Eight.f ((7941:ℕ):ℤ) = 40320*391189609643274540038094848 by decide] at h8
  refine ⟨⟨?_,?_,ThreeGates.start4⟩,⟨?_,?_,ThreeGates.start6⟩,⟨?_,?_,ThreeGates.start8⟩⟩ <;>
    simp only [later,ThreeGates.Later,zeros,ThreeGates.Zeros] <;> omega

theorem price_law : PriceLaw := by
  exact fun d => ⟨ThreeGates.price4 d,ThreeGates.price6 d,ThreeGates.price8 d⟩

theorem cheap_law : CheapLaw := by
  have h4 := quartic 82
  have h6 := sextic 11939
  have h8 := octic 7941
  rw [show Four.f ((82:ℕ):ℤ) = 24*1841024 by decide] at h4
  rw [show Six.f ((11939:ℕ):ℤ) = 720*4019276426563965157376 by decide] at h6
  rw [show Eight.f ((7941:ℕ):ℤ) = 40320*391189609643274540038094848 by decide] at h8
  unfold CheapLaw n7941 n11939 cheap both deny later ThreeGates.Later zeros ThreeGates.Zeros reaches
  omega

theorem relay_law : RelayLaw := by
  intro k d c pos a b n l h
  exact ThreeGates.chain pos a b l h

theorem start_law : StartLaw := by
  exact ⟨ThreeGates.gate6at12,ThreeGates.gate8at16⟩

theorem split_at (k c : ℕ)
    (bound : ∀ n, later k n → Extra n k → reaches k c n) (n : ℕ) :
    widthCost n k ↔ n=2*k+1 ∨ high k c n := by
  constructor
  · intro h
    by_cases eq : n = 2*k+1
    · exact Or.inl eq
    have past := lower_half n k h
    have l : later k n := lt_of_le_of_ne past (Ne.symm eq)
    have big : 2^c ≤ ways n k := bound n l h
    obtain ⟨_,b,e⟩ := (power_iff n k).mp h
    rw [e] at big
    exact Or.inr ⟨l,b,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp big,e⟩
  · rintro (rfl | ⟨l,b,_,h⟩)
    · exact halfway k
    · exact (power_iff n k).mpr ⟨by unfold later ThreeGates.Later at l; omega,b,h⟩

theorem map_law : MapLaw := by
  intro n k h
  have h4 := split_at 4 26 (fun _ => ThreeGates.large4) n
  have h6 := split_at 6 72 (fun _ => ThreeGates.large6) n
  have h8 := split_at 8 101 (fun _ => ThreeGates.large8) n
  unfold leN at h
  unfold iffP tailCase either both eqN expected
  interval_cases k <;> norm_num [listed]
  · exact zero_iff n
  · exact one_iff n
  · exact two_iff n
  · exact three_iff n
  · exact h4
  · exact five_iff n
  · exact h6
  · exact seven_iff n
  · exact h8
  · exact nine_iff n

theorem separate (n k : ℕ) : expected n k → ¬tailCase n k := by
  unfold tailCase both either eqN high later ThreeGates.Later expected
  rintro a (⟨rfl,l,_⟩|⟨rfl,l,_⟩|⟨rfl,l,_⟩) <;> norm_num [listed] at a l <;> omega

theorem obstruction_law : ObstructionLaw := by
  intro n k h
  have m := map_law n k h
  have a := separate n k
  unfold iffP deny
  unfold iffP either at m
  tauto

/- The following last step is checked on this side only. Its three
   dependencies are precisely the unbounded algebraic exclusions. -/
theorem no_tail (n k : ℕ) : ¬ tailCase n k := by
  unfold tailCase either both eqN high
  rintro (⟨rfl,_,b,l,h⟩|⟨rfl,_,b,l,h⟩|⟨rfl,_,b,l,h⟩)
  · apply Four.high_impossible n (b+3) (by omega)
    rw [← quartic, h, pow_add]
    push_cast
    ring
  · apply Six.high_impossible n (b+4) (by omega)
    rw [← sextic, h, pow_add]
    push_cast
    ring
  · apply Eight.high_impossible n (b+7) (by omega)
    rw [← octic, h, pow_add]
    push_cast
    ring

theorem complete_map (n k : ℕ) (h : k ≤ 9) : Extra n k ↔ Window.Warning.listed n k :=
  (obstruction_law n k h).mpr (no_tail n k)

theorem sender (n k : ℕ) (h : k ≤ 9) :
    ¬ Adequate n k true (width (size n k false)) ↔ widthCost n k :=
  (guard_fails_iff n k h).trans (complete_map n k h).symm

end NineLimits
