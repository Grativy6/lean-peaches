import MomentMotion

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

/-- The low B bits fix the next quadratic price. One known transfer
    gives an exact representative for both required digits. -/
structure Anchor (A p D B W x : ℕ) : Prop where
  dom : Dominant A p
  high : 8 ≤ A
  lo : A < 2^D
  old : 1 ≤ B
  wide : B ≤ W
  forced : (B:ℤ)+1-p ≤ (((A+1)/2:ℕ):ℤ)-Nat.log 2 A
  inside : A ≤ x%2^B
  width : (W:ℤ)+1-p=constantOrder x A-D
  cap : ∀ k, k%2^B=x%2^B → symbol k A D ≤ 2
  price : ∀ k, k%2^B=x%2^B → Exact (moment A k 2) (constantOrder x A-2*D)
  sent : symbol x (A+2^D) (D+1)=3

variable {x : ℕ}

theorem mature (big : 8 ≤ A) (lo : A < 2^q) : 4 ≤ q := by
  by_contra! bad
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : q ≤ 3)
  omega

theorem Anchor.start (w : Anchor A p D B W x) : Seed x A D := by
  have := w.cap x rfl
  have := Flow.balance x w.lo
  have := w.sent
  exact ⟨w.lo,by omega,by omega⟩

theorem Anchor.candidate (w : Anchor A p D B W x) : Candidate x A D :=
  locate (mature w.high w.lo) w.start

theorem Anchor.constant (w : Anchor A p D B W x) (same : k%2^B=x%2^B) :
    constantOrder k A=constantOrder x A := by
  have eq := equal_cost w.inside same.symm
  unfold Run.cost at eq
  unfold constantOrder
  omega

theorem Anchor.low_bits (w : Anchor A p D B W x) (parity : k%2=x%2)
    (hit : Seed k A q) : k%2^B=x%2^B := by
  have need := (seed_precision (mature w.high hit.1) hit).of_le w.forced
  have haveX := (seed_precision (mature w.high w.lo) w.start).of_le w.forced
  exact (w.dom.precision parity w.old).mp (haveX.sub need)

theorem Anchor.depth (w : Anchor A p D B W x) (same : k%2^B=x%2^B) :
    D=Seeds.depth k A := by
  have order := w.price k same
  apply depth_eq _ order <;> rw [w.constant same] <;> omega

theorem Anchor.seed (w : Anchor A p D B W x) (parity : k%2=x%2) :
    Seed k A q ↔ q=D ∧ k%2^W=x%2^W := by
  have initial := w.candidate.linear
  have test := w.dom.precision parity (w.old.trans w.wide)
  rw [w.width] at test
  constructor
  · intro hit
    have same := w.low_bits parity hit
    have c := locate (mature w.high hit.1) hit
    have eq := c.atDepth.trans (w.depth same).symm
    have value := c.linear
    rw [eq,w.constant same] at value
    exact ⟨eq,test.mp (initial.sub value)⟩
  rintro ⟨rfl,word⟩
  have same : k%2^B=x%2^B := Nat.ModEq.of_dvd (pow_dvd_pow 2 w.wide) (show k ≡ x [MOD 2^W] from word)
  have left : A ≤ k%2^B := by rw [same];exact w.inside
  have ready := w.price k same
  refine build (mature w.high w.lo) ⟨left.trans (Nat.mod_le _ _),w.candidate.short,ready.ne,
    w.depth same,?_⟩ (w.cap k same)
  rw [w.constant same]
  simpa using initial.sub (test.mpr word)

end Stripes.Reentry
