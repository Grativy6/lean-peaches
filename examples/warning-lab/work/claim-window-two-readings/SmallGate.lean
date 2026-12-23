import HighGate

namespace Window.Samples
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1200000

-- Reduce the sixteen long binary endings to one 17-bit reading each.
-- Each entry below has a separate proof against the computed ending.
def short17 (i : ℕ) : ℕ := ![93460,20194,40199,97328,1954,77354,20194,126761,72619,113874,71796,86132,55211,100674,3097,67839] ⟨i%16,by omega⟩
def pass17 (i h : ℕ) := gate 16 17 (short17 i + 2*h)
def PairCheck (i : ℕ) :=
  climb 4 i 19 % mask 17 = short17 i ∧
    ∀ h : Fin 586, pass17 i h.val = true ↔ i=13 ∧ h.val=585
instance (i : ℕ) : Decidable (PairCheck i) := by unfold PairCheck;infer_instance

end Window.Samples
