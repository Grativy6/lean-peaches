import LeadingBit
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {u t d r g i v x y p j : ℕ}

/-- The predicted output digit is exact for every pair in the class. -/
def Always (u t d r g i v : ℕ) :=
  ∀ x y p j, LaneAt g i x → LaneAt g i y → splitAtBit x y j →
    p+v=u+2*t+j → splitAtBit (left u d r x y) (left u d r y x) p

theorem all_or_none (h : Regular u t r) (b : Edge u t d g i v) :
    Always u t d r g i v ↔ ¬delayed u t d r g i v := by
  constructor
  · intro a
    obtain ⟨f,F,G⟩ := test_pair g i
    have e : testBit u t g v+v=u+2*t+(g+1) := by
      have := b.bill_bound;unfold testBit;omega
    exact (a _ _ _ _ f F G e).2
  · intro fast x y p j X Y first pay
    obtain ⟨l,m⟩ := one_pair h b X Y first pay
    exact ⟨l,m.not.mpr fast⟩

theorem band_always (h : Regular u t r) (b : Band u t d g)
    (o : Odd i) (le : i≤d) : Always u t d r g i (depthAt d i) := by
  intro x y p j X Y first pay
  exact (exact_at h (b.near o.pos le) (X.odd o) (Y.odd o) X Y pay).mpr first

def scale (d : ℕ) := (d-1).log2

theorem scale_bound (d : ℕ) : d≤window (scale d) := by
  by_cases h : d-1=0
  · have := Nat.two_pow_pos (scale d+1)
    unfold window;omega
  have a := (Nat.log2_lt h).mp (Nat.lt_succ_self _)
  unfold scale window;omega

theorem scaled (h : Regular u t r) (pd : 0 < d) (lim : d≤span u t) :
    Band u t d (scale d) := by
  have hi := h.high
  have low : scale d≤budget u t := by
    by_cases hz : d-1=0
    · simp [scale,hz]
    rw [span_eq hi] at lim
    have a := (Nat.log2_lt hz).mpr (by unfold window at lim; omega : d-1<2^(budget u t+1))
    unfold scale
    omega
  exact ⟨pd,scale_bound _,by unfold budget at low;omega⟩

def safeThrough (u t r stop : ℕ) := ∀ d, 0 < d → d ≤ stop →
  ∀ i, Odd i → i≤d → Always u t d r (scale d) i (depthAt d i)

theorem guaranteed (h : Regular u t r) : safeThrough u t r (span u t) :=
  fun _ p l _ o i => band_always h (scaled h p l) o i

theorem expected_137 (i : ℕ) : left 3 17 1 i (i+32) =
    (i+32)*(along (8*i-1) 137).2 := by
  rw [left,count,along_exact];rfl

theorem small : Regular 3 0 1 := ⟨by decide,by unfold HasDepth;decide,by decide⟩

theorem seventeen (o : Odd i) (le : i≤17) : Edge 3 0 17 4 i (depthAt 17 i) :=
  ⟨o,le,by decide,true_depth (bill_pos o.pos le),by omega⟩

theorem delayed137 (i : ℕ) (o : Odd i) (le : i≤17) :
    delayed 3 0 17 1 4 i (depthAt 17 i) ↔ i=1 ∨ i=17 := by
  have md := Nat.odd_iff.mp o
  have vals : i=1 ∨ i=3 ∨ i=5 ∨ i=7 ∨ i=9 ∨ i=11 ∨ i=13 ∨ i=15 ∨ i=17 := by omega
  have e (x : ℕ) : count 3 17 1 x=(along (8*x-1) 137).2 := by
    rw [along_exact];rfl
  simp only [delayed,left,e]
  rcases vals with h|h|h|h|h|h|h|h|h <;> subst i <;> decide +kernel

theorem sharp_sixteen (n : ℕ) : safeThrough 3 0 1 n ↔ n≤16 := by
  constructor
  · intro all
    by_contra! high
    have fail := (delayed137 1 (by decide) (by decide)).mpr (.inl rfl)
    apply (all_or_none small (seventeen (by decide : Odd 1) (by decide))).mp _ fail
    exact all 17 (by decide) high 1 (by decide) (by decide)
  · exact fun l d p b => guaranteed small d p (b.trans l)

end Window.Many
