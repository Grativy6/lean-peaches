import CleanPeaches.FiniteWindow
import CleanPeaches.Replay

example : CleanPeaches.FiniteWindowBudget → _root_.RiemannHypothesis :=
  CleanPeaches.rh_of_finite_windows
run_cmd CleanPeaches.Replay.declaration `CleanPeaches.rh_of_finite_windows
