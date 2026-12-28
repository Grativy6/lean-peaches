import SignalTable

noncomputable section
namespace Signal
open Window.Spill Window.Warning.Lift Window.Census Finset

theorem uniform (m b : Nat) : seen (2^m) b=2^m := by
  rw [seen,as_rows,census,Nat.log2_two_pow]
  have one (i : Nat) : Window.Census.count (2^m) m 0 i b 0=1 := by
    have U := class_size (inverse m (2^m) i 0 b) b 0 (inverse_range _ _ _ _ _)
    rw [Nat.add_zero,Nat.pow_zero] at U
    simp only [Window.Census.count,Nat.sub_zero,yes,Window.Samples.stride,Nat.add_zero,dyadic_inverse]
    exact U
  simp [one]

end Signal
