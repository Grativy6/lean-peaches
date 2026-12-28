import FourStreams

namespace Shifted
open Window.K Window.Turn Window.Warning Window.EvenRoot FourStreams
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

theorem receipts : inputsA ∧ inputsB ∧ onlyRun :=
  ⟨⟨EarlySignal.reading18_0,EarlySignal.reading18_1⟩,
    ⟨EarlySignal.reading20_0,EarlySignal.reading20_1⟩,
    fun i => (sole_window i).mp⟩

theorem old (n k : ℕ) (which : k=18 ∨ k=20) (short : n.log2<33554432) :
    width (Window.K.size n k true)=width (Window.K.size n k false)+1 ↔ n=2*k+1 :=
  original_law receipts.1 receipts.2.1 n k which short

theorem later18 (n : ℕ) (short : n.log2<33554443) :
    width (Window.K.size n 18 true)=width (Window.K.size n 18 false)+1 ↔ n=37 :=
  extra_alaw receipts.1 n short

theorem later20 (n : ℕ) (short : n.log2<33554444) :
    width (Window.K.size n 20 true)=width (Window.K.size n 20 false)+1 ↔ n=41 :=
  extra_blaw receipts.2.1 n short

theorem costs (d : ℕ) :
    (EarlySignal.SafeEverywhere 9 0 11 d ↔ 20≤d) ∧
    (EarlySignal.SafeEverywhere 9 1 11 d ↔ 16≤d) ∧
    (EarlySignal.SafeEverywhere 10 0 27 d ↔ 6≤d) ∧
    (EarlySignal.SafeEverywhere 10 1 27 d ↔ 1≤d) :=
  ⟨even_alaw receipts.1 d,odd_alaw receipts.1 d,even_blaw receipts.2.1 d,odd_blaw receipts.2.1 d⟩

theorem location (s : ℕ) :
    EarlySignal.Test 10 0 27 s 5 ↔ s=187695798 :=
  only_law receipts.2.1 receipts.2.2 s

theorem two_dates :
    Window.EvenRoot.startAt+27=187695798 ∧ 2*187695798=375391596 ∧
    Window.EvenRoot.patch 10 0 startAt 32 ∧ ¬Window.EvenRoot.patch 10 0 startAt 33 ∧
    ¬EarlySignal.Test 10 0 27 startAt 0 ∧ EarlySignal.Test 10 0 27 187695798 5 ∧
    ¬EarlySignal.Test 10 0 27 187695798 6 :=
  ⟨rfl,rfl,recovered.1,recovered.2,(before_law receipts.2.1).2,moved_law receipts.2.1⟩

end Shifted
