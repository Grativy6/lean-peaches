import clients.TurnGrid

namespace CleanPeaches.TurnGrid

theorem checked_prefix : ∀ k : Fin 900, countPiece (k.val+1) =
    countPiece k.val + (if mask (k.val+1) then 1 else 0) := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 50000000 in
theorem checked_bands : pass 684 64 = true := by decide +kernel

end CleanPeaches.TurnGrid
