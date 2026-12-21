/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import OneEdge.Result

/-!
The proposition below adapts lines 48–55 of GraphConjecture392f.lean,
google-deepmind/formal-conjectures at 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6.
Changes by Christopher D. Pang with Hearthline (OpenAI Codex), December 2026.
We quantify over the graph at universe zero, negate the universal claim,
and prove that negation. Only the upstream definitions are imported.
-/
namespace OneEdge
open SimpleGraph

/-- The concrete regression test. Pair includes the very same optimal
set for both graphs, the deletion equation, and both matching numbers. -/
theorem example163 :
    Pair 5 ∧ Fintype.card (V 5) = 163 ∧ (chosen 5).card = 87 ∧
    (∀ on, (graph 5 on).matchingNumber = 81) ∧
    (X (graph 5 true)).card = 78 ∧ (X (graph 5 false)).card = 2 ∧
    rhs (graph 5 true) = 162 ∧ rhs (graph 5 false) = 86 := by
  have p : Pair 5 := switch (by decide)
  refine ⟨p, p.size, p.count, ?_, p.xClosed, openXCount 5, ?_, ?_⟩
  · intro on
    rw [p.matching]
    exact (show ((81 : ℕ) : ℝ) = 81 by simp)
  · rw [p.before]
    exact (show ((162 : ℕ) : ℝ) = 162 by simp)
  · rw [p.after]
    exact (show ((86 : ℕ) : ℝ) = 86 by simp)

open scoped Classical in
/-- Negation of the unrestricted statement at Type 0. The six lines
starting with let Ad have the same text as the upstream conclusion. -/
theorem refute392f :
    ¬ ∀ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Connected → 2 < Fintype.card α →
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card := by
  intro h
  have p := example163
  have impossible := h (graph 5 false) (p.1.conn false) (by rw [p.2.1]; decide)
  change ((graph 5 false).kDominationNumber 2 : ℝ) ≤ rhs (graph 5 false) at impossible
  exact (not_le_of_gt (everyGap 1 (by decide)).2.2.2) impossible

end OneEdge
