import PaidWord
namespace Extended
open PaidWord Window.K Window.Warning Window.Turn Window.Warning.Lift
set_option exponentiation.threshold 20000

theorem supplied : early ∧ addresses ∧ clean ∧ tails := by
  obtain ⟨low,source,checked,last⟩ := ExtraRun.evidence
  refine ⟨low,?_,checked,last⟩
  intro n later
  obtain ⟨m,big,short,mod0,_,inc⟩ := source n later
  exact ⟨m,big,short,mod0,inc⟩

theorem old (n : ℕ) (size0 : n.log2<33554432) :
    width (size n 16 true)=width (size n 16 false)+1 ↔ n=33 :=
  original_law supplied.1 supplied.2.2.1 n size0

theorem firstSaving (n : ℕ) (size0 : n.log2<33554434) :
    width (size n 16 true)=width (size n 16 false)+1 ↔ n=33 :=
  two_more_law supplied.1 supplied.2.2.1 n size0

theorem lastSaving (n : ℕ) (size0 : n.log2<33555469) :
    width (size n 16 true)=width (size n 16 false)+1 ↔ n=33 :=
  longer_law supplied.2.1 supplied.2.2.1 supplied.2.2.2 n size0

theorem threshold (n : ℕ) (h : Later n) : 33555469 ≤ n.log2 := by
  by_contra! small
  exact h.2 ((lastSaving n small).mp h.1)

theorem sample : 33555469=33554432+1037 ∧
    8278+7=ExtraRun.count ∧ ExtraRun.tail 0%128=81 ∧
    ExtraRun.word 14 / 2^8278=81 := by decide +kernel
end Extended
