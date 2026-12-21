import OneEdge.Observers

/-!
# Shared information for deciding membership in X
A decoder can depend on the label set, the radius and the observer's name.
The message may depend on the graph but must serve every vertex simultaneously.
-/
namespace OneEdge
open SimpleGraph Finset

abbrev Reading (α : Type) := (α → ℕ) × (α → Finset α)
abbrev Bits (b : ℕ) := Fin b → Bool

variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def readAt (G : SimpleGraph α) [DecidableRel G.Adj] (o : α) (R : ℕ) :
    Reading α :=
  (G.dist o, fun v => if G.dist o v ≤ R then G.neighborFinset v else ∅)

/-- Fixed message length, arbitrary deterministic decoder, no efficiency restriction. -/
def Fits (β : Type) [Fintype β] [DecidableEq β] (R b : ℕ) : Prop :=
  ∃ decode : β → Reading β → Bits b → Prop,
    ∀ (G : SimpleGraph β) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card β → G.maxDegree ≤ 3 →
      ∃ msg : Bits b, ∀ o, decode o (readAt G o R) msg ↔ o ∈ X G

/-- Use the lists only. Each qualifying neighbor is counted just once. -/
def qualifying (lists : α → Finset α) (o : α) (d : ℕ) : Finset α :=
  (lists o).filter fun w => ∃ u ∈ lists w, (lists u).card = d

variable (G : SimpleGraph α) [DecidableRel G.Adj]

theorem memXhits (o : α) :
    o ∈ X G ↔ (qualifying (fun x => G.neighborFinset x) o G.minDegree).card = 1 := by
  have eq : G.neighborFinset o ∩ N G (univ.filter fun v => G.degree v = G.minDegree)
      = qualifying (fun x => G.neighborFinset x) o G.minDegree := by
    ext w
    simp only [N, qualifying, mem_inter, mem_filter, mem_univ, true_and, mem_neighborFinset, card_neighborFinset_eq_degree]
    grind [SimpleGraph.Adj.symm]
  simp [X, eq]

omit [DecidableEq α] in
theorem localHits (o : α) {R : ℕ} (hR : 2 ≤ R) (d : ℕ) :
    qualifying (readAt G o R).2 o d = qualifying (fun x => G.neighborFinset x) o d := by
  let f := (readAt G o R).2
  have near (v : α) (hv : G.dist o v ≤ R) : f v = G.neighborFinset v := by
    simp [f, readAt, hv]
  change qualifying f o d = _
  unfold qualifying
  rw [near o (by simp)]
  apply filter_congr
  intro w hw
  rw [mem_neighborFinset] at hw
  have dw := dist_eq_one_iff_adj.mpr hw
  rw [near w (by omega)]
  apply exists_congr
  intro u
  apply and_congr_right
  intro hu
  rw [mem_neighborFinset] at hu
  have step := oneStep hu.symm o
  rw [near u (by omega)]

/-- In a cubic graph the degree-two test counts zero while X counts three.
The two predicates testing for a count of exactly one still agree. -/
theorem degreeTest (conn : G.Connected) (hn : 2 < Fintype.card α)
    (max3 : G.maxDegree ≤ 3) (o : α) :
    (qualifying (fun x => G.neighborFinset x) o (if G.minDegree = 1 then 1 else 2)).card = 1 ↔ o ∈ X G := by
  let _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have lo := conn.preconnected.minDegree_pos_of_nontrivial
  have hi := G.minDegree_le_maxDegree
  rw [memXhits]
  by_cases h1 : G.minDegree = 1
  · simp [h1]
  by_cases h2 : G.minDegree = 2
  · simp [h2]
  have h3 : G.minDegree = 3 := by omega
  have cub (v : α) : G.degree v = 3 := by
    have := G.minDegree_le_degree v
    have := G.degree_le_maxDegree v
    omega
  have all : qualifying (fun x => G.neighborFinset x) o 3 = G.neighborFinset o := by
    apply filter_true_of_mem
    intro w hw
    rw [mem_neighborFinset] at hw
    exact ⟨o, by rw [mem_neighborFinset]; exact hw.symm,
      by rw [card_neighborFinset_eq_degree, cub]⟩
  have none : qualifying (fun x => G.neighborFinset x) o 2 = ∅ := by
    ext v
    simp [qualifying,cub]
  simp [h3,all,none,cub]

omit [DecidableEq α] in
/-- The transmitted bit is precisely the presence of a leaf. -/
theorem leafFlag (conn : G.Connected) (hn : 2 < Fintype.card α) :
    G.minDegree = 1 ↔ ∃ v, G.degree v = 1 := by
  let _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro eq
    obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
    exact ⟨v,hv.symm.trans eq⟩
  · rintro ⟨v,hv⟩
    have := conn.preconnected.minDegree_pos_of_nontrivial
    have := G.minDegree_le_degree v
    omega

theorem oneBit (β : Type) [Fintype β] [DecidableEq β] {R : ℕ} (hR : 2 ≤ R) :
    Fits β R 1 := by
  refine ⟨fun o data msg => (qualifying data.2 o (if msg 0 then 1 else 2)).card = 1, ?_⟩
  intro H inst conn hn hmax
  refine ⟨fun _ => decide (∃ v, H.degree v = 1), ?_⟩
  intro o
  simp only [decide_eq_true_eq, ← leafFlag H conn hn, localHits H o hR]
  exact degreeTest H conn hn hmax o

theorem zeroFails (R : ℕ) : ∃ r, ¬ Fits (V r) R 0 := by
  obtain ⟨r,p,o,fail⟩ := noClassifier R
  refine ⟨r,?_⟩
  rintro ⟨decode,ok⟩
  apply fail
  refine ⟨fun data => decode o data Fin.elim0,?_⟩
  intro on
  obtain ⟨msg,hm⟩ := ok (graph r on) (p.conn on) (by rw [p.size]; omega)
    (by rw [p.maximum])
  have he : msg = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [he] at hm
  exact hm o

/-- The full membership vector is always a valid broadcast. -/
theorem tableBits (β : Type) [Fintype β] [DecidableEq β] (R : ℕ) :
    Fits β R (Fintype.card β) := by
  let e := Fintype.equivFin β
  refine ⟨fun o _ msg => msg (e o) = true,?_⟩
  intro H inst _ _ _
  refine ⟨fun i => decide (e.symm i ∈ X H),?_⟩
  intro o
  simp
end OneEdge
