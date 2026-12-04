import CleanPeaches.ZetaBridge
import CleanPeaches.Replay

example : CleanPeaches.SubpowerRowEnergy → _root_.RiemannHypothesis :=
  CleanPeaches.rh_of_subpower_row_energy
run_cmd CleanPeaches.Replay.declaration `CleanPeaches.rh_of_subpower_row_energy
