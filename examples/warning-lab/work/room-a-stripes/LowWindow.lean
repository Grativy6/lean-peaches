import ReturnDigits
import SmallerCut

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r C D W : ℕ} {β : ℤ}

/-- All data concern a short initial word. There is no assumed
    successful seed, loss, or transfer at the proposed late depth. -/
structure WindowData (A b : ℕ) (β : ℤ) : Prop where
  dom : Dominant A 3
  high : 128 ≤ A
  even : 2 ∣ A
  short : b < 2^19
  support : A ≤ b ∨ 16 ≤ Nat.log 2 A
  low : -2 ≤ β
  top : β ≤ 2
  linear : High (moment A b 1) 17
  square : ∀ k, k%2^19=b → Exact (moment A k 2) β
  cap : ∀ k q, k%2^19=b → 14 ≤ q → A < 2^q → symbol k A q ≤ 2

def atLevel (C : ℕ) (β : ℤ) := (C-β).toNat/2
def length (C : ℕ) (β : ℤ) := C+2-atLevel C β

theorem WindowData.prices (w : WindowData A b β) (big : A ≤ C) :
    14 ≤ atLevel C β ∧
    2*(atLevel C β:ℤ)+β ≤ C ∧ C ≤ 2*(atLevel C β:ℤ)+β+1 ∧
    19+6 ≤ length C β ∧ (length C β:ℤ)-2=C-(atLevel C β:ℤ) ∧
    length C β-6 < atLevel C β ∧ atLevel C β ≤ C := by
  have := w.high
  have := w.low
  have := w.top
  unfold length atLevel
  omega

theorem WindowData.fits (w : WindowData A b β) (big : A ≤ C) :
    A ≤ tri (atLevel C β+1) ∧ A < 2^(atLevel C β) := by
  have ⟨past,_,hi,_⟩ := w.prices big
  have room : A ≤ 2*atLevel C β+3 := by have := w.top;omega
  have h : 2*atLevel C β+3 ≤ tri (atLevel C β+1) := by
    generalize atLevel C β=d at *
    unfold tri
    have : 2*(2*d+3) ≤ (d+1)*(d+1+1) := by nlinarith
    omega
  exact ⟨room.trans h, (room.trans h).trans_lt (past_tri (by omega))⟩

theorem WindowData.low_bits (w : WindowData A b β) (parity : k%2=b%2) :
    High (moment A k 1) 17 ↔ k%2^19=b := by
  have same := w.dom.precision parity (by decide : 1 ≤ 19)
  rw [Nat.mod_eq_of_lt w.short] at same
  constructor
  · exact fun h => same.mp (w.linear.sub h)
  intro hit
  simpa using w.linear.sub (same.mpr hit)

theorem WindowData.forced (w : WindowData A b β) (parity : k%2=b%2) (h : Seed k A q) :
    k%2^19=b := by
  have room := three_log A
  have high := w.high
  apply (w.low_bits parity).mp
  exact (seed_precision (mature (by omega) h.1) h).of_le (by omega)

/-- Lift by exact single-bit changes from the already checked word.
    No coefficient of the large target polynomial is evaluated. -/
theorem WindowData.lift (w : WindowData A b β) (n : ℕ) (lo : 19 ≤ n) :
    ∃ x < 2^n, x%2^19=b ∧ High (moment A x 1) ((n:ℤ)-2) := by
  induction n,lo using Nat.le_induction with
  | base => exact ⟨_,w.short,Nat.mod_eq_of_lt w.short,w.linear⟩
  | succ j ge ih =>
    obtain ⟨x,lt,rem,hit⟩ := ih
    rw [pow_succ,show ((j+1:ℕ):ℤ)-2=(j:ℤ)-2+1 by omega]
    by_cases good : High (moment A x 1) ((j:ℤ)-2+1)
    · exact ⟨x,by omega,rem,good⟩
    have step := w.dom.first x (by omega : 1 ≤ j) (N:=2^j)
      (by rw [Nat.cast_pow,Nat.cast_ofNat];exact OrderTwo.pow _)
    rw [show (j:ℤ)+1-(3:ℕ)=j-2 by omega] at step
    have next := cancel_equal step (visible hit good)
    rw [sub_add_cancel] at next
    exact ⟨2^j+x,by omega,by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd
      (pow_dvd_pow 2 ge),zero_add,Nat.mod_mod,rem],next⟩

end Stripes.Lifted
