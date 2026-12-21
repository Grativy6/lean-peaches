import OneEdge.Spine
import OneEdge.Flips

/-! The observer knows the whole labelled distance row, plus the complete
neighbour list at every vertex within a radius, including the boundary. -/
namespace OneEdge
open SimpleGraph Kind Spacer
variable {r : ℕ}

def central (i : I r) : Prop := 2*i.val + 2 ≤ 3*r ∧ 3*r ≤ 2*i.val + 4

theorem oddCenter (t : ℕ) (i : I (2*t+1)) : central i ↔ i.val = 3*t := by
  unfold central
  omega

theorem evenCenters (t : ℕ) (i : I (2*t+2)) :
    central i ↔ i.val = 3*t+1 ∨ i.val = 3*t+2 := by
  unfold central
  omega

theorem spacerRow (hr : 1 ≤ r) (j : Spacer) :
    ¬ ∀ w, (graph r true).dist (z j) w = (graph r false).dist (z j) w := by
  rw [rowIff (link r) (cut r) (connected r false)]
  have ha := endpointDistance false (z (r := r) j)
  have hb := endpointDistance true (z (r := r) j)
  change (graph r false).dist (z j) (z z3) = _ at ha
  change (graph r false).dist (z j) (c (last r) S) = _ at hb
  rw [ha,hb]
  cases j <;> simp [height,axis] <;> omega

theorem twinFlip (hr : 1 ≤ r) (i : I r) (k : Kind) (hk : depth k = 4) :
    c i k ∈ X (graph r true) ∧ c i k ∉ X (graph r false) := by
  cases k <;> simp [depth] at hk
  all_goals simp [closedX,openX,bit,nbr,c,z,memB hr,inB]

/-- A complete distance row and exact neighbour lists out to radius R. -/
noncomputable def view (on : Bool) (o : V r) (R : ℕ) :
    (V r → ℕ) × (V r → Finset (V r)) :=
  ((graph r on).dist o, fun v => if (graph r on).dist o v ≤ R then
    (graph r on).neighborFinset v else ∅)

theorem lastChanges (r : ℕ) :
    (graph r true).neighborFinset (c (last r) S) ≠
    (graph r false).neighborFinset (c (last r) S) := by
  intro e
  have he : z z3 ∈ (graph r true).neighborFinset (c (last r) S) := by
    rw [mem_neighborFinset]
    exact (link r).symm
  rw [e, mem_neighborFinset, cut, deleteEdges_adj] at he
  exact he.2 (by simp)

theorem viewIff (o : V r) (R : ℕ) :
    view true o R = view false o R ↔
    (∀ w, (graph r true).dist o w = (graph r false).dist o w) ∧
    R < (graph r false).dist o (z z3) ∧ R < (graph r false).dist o (c (last r) S) := by
  simp only [view, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨row,near⟩
    refine ⟨row,?_,?_⟩
    · by_contra! h
      exact z3_changes r (by simpa only [row, h, ite_true] using near (z z3))
    · by_contra! h
      exact lastChanges r (by simpa only [row, h, ite_true] using near (c (last r) S))
  · rintro ⟨row,hl,hr⟩
    refine ⟨row,fun v => ?_⟩
    rw [row]
    split
    · apply sameNeighbors v
      · rintro rfl; omega
      · rintro rfl; omega
    · rfl

/-- The sharp radius for each vertex in a cell. -/
theorem exactView (i : I r) (k : Kind) (R : ℕ) :
    view true (c i k) R = view false (c i k) R ↔
      central i ∧ R < (3*r+3)/2 + depth k := by
  rw [viewIff,cellRowIff,leftDistance,rightDistance]
  unfold central
  omega

theorem fourAt163 (k : Kind) (hk : depth k = 4) :
    let o : V 5 := c ⟨6,by decide⟩ k
    o ∈ X (graph 5 true) ∧ o ∉ X (graph 5 false) ∧
    view true o 12 = view false o 12 ∧ view true o 13 ≠ view false o 13 := by
  dsimp only
  have ht := twinFlip (r := 5) (by decide) ⟨6,by decide⟩ k hk
  refine ⟨ht.1,ht.2,?_,?_⟩ <;> simp [exactView,central,hk]

/-- An exact prescribed positive gap, with an observer in a central cell
whose status flips despite equality of its labelled row and local data. -/
theorem hiddenGap (d : ℕ) (hd : 0 < d) :
    let r := d+4
    Pair r ∧ ((graph r false).kDominationNumber 2 : ℝ) = rhs (graph r false) + d ∧
    ∃ i : I r, ∀ k : Kind, depth k = 4 →
      c i k ∈ X (graph r true) ∧ c i k ∉ X (graph r false) ∧
      ∀ R, view true (c i k) R = view false (c i k) R ↔ R ≤ (3*r+3)/2 + 3 := by
  obtain ⟨pair,_,gap,_⟩ := everyGap d hd
  let i : I (d+4) := ⟨(3*(d+4)-2)/2,by omega⟩
  have hc : central i := by unfold central i; simp only; omega
  refine ⟨pair,gap,i,?_⟩
  intro k hk
  have ht := twinFlip (by omega) i k hk
  refine ⟨ht.1,ht.2,fun R => ?_⟩
  rw [exactView, hk, and_iff_right hc]
  omega

/-- No fixed-radius rule with the full distance row can classify X on
this family. The rule may also see r and the observer's name. -/
theorem noClassifier (R : ℕ) :
    ∃ r : ℕ, Pair r ∧ ∃ o : V r,
    ¬ ∃ f : ((V r → ℕ) × (V r → Finset (V r))) → Prop,
        ∀ on, f (view on o R) ↔ o ∈ X (graph r on) := by
  obtain ⟨pair,_,i,hi⟩ := hiddenGap (R+1) (by omega)
  obtain ⟨yes,no,eq⟩ := hi L rfl
  refine ⟨_,pair,c i L,?_⟩
  rintro ⟨f,hf⟩
  have accept := (hf true).mpr yes
  rw [(eq R).mpr (by omega)] at accept
  exact no ((hf false).mp accept)

/-- Among row-preserving observers, precisely the site and four deepest
vertices of each central cell change classification when r ≥ 5. -/
theorem centralFlips (hr : 5 ≤ r) (i : I r) (hi : central i) (k : Kind) :
    c i k ∈ changes r ↔ k = S ∨ depth k = 4 := by
  have h₁ : 1 ≤ r := by omega
  unfold central at hi
  have h0 : i ≠ 0 := by
    intro h; subst i; simp at hi; omega
  have hL : i ≠ last r := by
    intro h; subst i; simp [last] at hi; omega
  have hf : i ≠ firstIn r h₁ := by
    intro h; subst i; simp [firstIn] at hi; omega
  have hd : i ≠ down (last r) := by
    intro h; subst i; simp [down,last] at hi; omega
  rw [allChanges h₁]
  cases k
  case S =>
    have eq := cell h₁ i
    rw [blockCount h₁] at eq
    simp [h0,hL,hf,hd,bit] at eq
    simpa [c,z] using eq
  all_goals simp [depth,z,c,bit,closedX,nbr,memB h₁,inB,far,h0,hL]
end OneEdge
