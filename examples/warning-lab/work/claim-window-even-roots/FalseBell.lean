import BothLimits
namespace Window.EvenRoot
open Window.Turn

-- This candidate survives a 32-place question even when the
-- reader interprets the position correctly. It fails at 33.
def bell : ℕ := 147848581
def startAt : ℕ := 187695771
def panel := word 10 0 (digits 10 25)

theorem singleton_bit (b i : ℕ) : ((1:ℕ) <<< b).testBit i=true ↔ i=b := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]

theorem sole_window (i : ℕ) :
    (∀ t<32, panel.testBit (i+t)=true) ↔ i=bell := by
  change (∀ t<2^5, panel.testBit (i+t)=true) ↔ _
  rw [←ones_iff,panel,←((exact_test _ _ _).mp pass20_0).1,one_at_32,
    singleton_bit]
  rfl

theorem at_most (i : ℕ) :
    ¬(∀ t<33, panel.testBit (i+t)=true) := by
  intro h
  have a := (sole_window i).mp (fun t lt => h t (by omega))
  have b := (sole_window (i+1)).mp (by
    intro t lt
    rw [Nat.add_assoc]
    exact h _ (by omega))
  omega

theorem binary_address :
    startAt+32+bell=digits 10 25 ∧ 2*startAt=375391542 := by decide

theorem patch_iff {s d : ℕ} (lo : s+d≤digits 10 25) :
    patch 10 0 s d ↔ ∀ t<d, panel.testBit (digits 10 25-(s+d)+t)=true := by
  have a := drop 10 0 (s+d) (digits 10 25-(s+d))
  rw [show s+d+(digits 10 25-(s+d))=digits 10 25 by omega] at a
  unfold patch panel
  rw [sign20]
  simp only [←a,Nat.testBit_add,add_comm (digits 10 25-(s+d))]

theorem lost (s : ℕ) (fits : s+32≤digits 10 25) :
    patch 10 0 s 32 ↔ s=startAt := by
  rw [patch_iff fits,sole_window]
  have := binary_address.1
  omega

theorem recovered : patch 10 0 startAt 32 ∧ ¬patch 10 0 startAt 33 := by
  constructor
  · exact (lost startAt (by decide)).mpr rfl
  · rw [patch_iff (by decide)]
    exact at_most _

end Window.EvenRoot
