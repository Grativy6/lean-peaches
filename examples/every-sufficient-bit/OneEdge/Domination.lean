import OneEdge.Counts

/-! The same 2-dominating set is optimal in both graphs, for every r. -/
namespace OneEdge
open SimpleGraph Finset Kind Spacer
variable {r : ℕ}

theorem demand {D : Finset (V r)} {on : Bool}
    (hd : (graph r on).IsKDominating 2 D) (v : V r) :
    2 ≤ 2 * bit D v + ((nbr on v).map (bit D)).sum := by
  by_cases hv : v ∈ D
  · simp [bit, hv]
  · have hl := hd v hv
    rw [neighbor_count] at hl
    omega

/-- Only h touches the rest of the graph. The other eight demands
already force five selections, even if h itself has no demand. -/
theorem five {D : Finset (V r)} {on : Bool}
    (hd : (graph r on).IsKDominating 2 D) (i : I r) : 5 ≤ mass (bit D) i := by
  have da := demand hd (c i a)
  have db := demand hd (c i b)
  have dx := demand hd (c i x)
  have dy := demand hd (c i y)
  have dL := demand hd (c i L)
  have dM := demand hd (c i M)
  have dR := demand hd (c i R)
  have dT := demand hd (c i T)
  simp only [mass, c, nbr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    at da db dx dy dL dM dR dT ⊢
  have ah := bit_le D (c i h)
  have ax := bit_le D (c i x)
  have ay := bit_le D (c i y)
  have aa := bit_le D (c i a)
  have ab := bit_le D (c i b)
  simp only [c] at ah ax ay aa ab
  omega

def atNat (f : I r → ℕ) (i : ℕ) : ℕ := if h : i < 3*r+1 then f ⟨i,h⟩ else 0

theorem groups_aux (n : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (3*n+1), f j =
      f 0 + ∑ i ∈ range n, (f (3*i+1) + f (3*i+2) + f (3*i+3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ _ (n := 3*n+3), sum_range_succ _ (n := 3*n+2),
        sum_range_succ _ (n := 3*n+1), ih, sum_range_succ]
    omega

def triple (f : I r → ℕ) (i : ℕ) :=
  atNat f (3*i+1) + atNat f (3*i+2) + atNat f (3*i+3)

theorem groups (f : I r → ℕ) :
    ∑ i, f i = f 0 + ∑ i ∈ range r, triple f i := by
  change (∑ i : Fin (3*r+1), f i) = _
  rw [sum_fin_eq_sum_range]
  exact groups_aux r (atNat f)

theorem oneTriple {D : Finset (V r)} {on : Bool}
    (hd : (graph r on).IsKDominating 2 D) (i : ℕ) (hi : i < r) :
    1 ≤ triple (fun j => bit D (c j S)) i := by
  let j : I r := ⟨3*i+2, by omega⟩
  have bound := demand hd (c j S)
  have le := bit_le D (c j h)
  have ne : j.val ≠ 3*r := by dsimp [j]; omega
  have pos : j.val ≠ 0 := by dsimp [j]; omega
  simp only [nbr, c, left, right, ne, pos, false_and, ite_false, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero] at bound
  have a1 : down j = (⟨3*i+1, by omega⟩ : I r) := by ext; simp [j, down]
  have a3 : up j = (⟨3*i+3, by omega⟩ : I r) := by ext; simp [j, up]; omega
  rw [a1, a3] at bound
  have h1 : 3*i+1 < 3*r+1 := by omega
  have h2 : 3*i+2 < 3*r+1 := by omega
  have h3 : 3*i+3 < 3*r+1 := by omega
  simp only [triple, atNat, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, c, j] at le bound ⊢
  omega

theorem lower {D : Finset (V r)} {on : Bool}
    (hd : (graph r on).IsKDominating 2 D) : 5*(3*r+1)+r+2 ≤ D.card := by
  have hb := Finset.sum_le_sum (s := univ) (fun i _ => five hd i)
  have ht := Finset.sum_le_sum (s := range r) (fun i hi => oneTriple hd i (mem_range.mp hi))
  have hc : Fintype.card (I r) = 3*r+1 := Fintype.card_fin _
  simp only [sum_const, card_univ, hc, card_range, smul_eq_mul, mul_one] at hb ht
  have e1 := demand hd (z z1)
  have e2 := demand hd (z z2)
  have b1 := bit_le D (z z1)
  have b2 := bit_le D (z z2)
  simp only [z, nbr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    at e1 e2 b1 b2
  rw [split_card, groups]
  unfold z
  omega

def mark : V r → Prop
  | .inl z2 => False
  | .inl _ => True
  | .inr (i, S) => i.val % 3 = 2
  | .inr (_, a) | .inr (_, b) | .inr (_, h) | .inr (_, L) | .inr (_, M) => True
  | .inr _ => False

noncomputable def chosen (r : ℕ) : Finset (V r) := by
  classical
  exact univ.filter mark

@[simp] theorem mem_chosen (v : V r) : v ∈ chosen r ↔ mark v := by
  classical
  simp [chosen]

theorem achieves (r : ℕ) (on : Bool) : (graph r on).IsKDominating 2 (chosen r) := by
  intro v hv
  rw [neighbor_count]
  rcases v with (_|_|_) | ⟨i,k⟩
  all_goals try cases k
  all_goals simp [mark] at hv
  all_goals simp [nbr, bit, c, z, mark, left, right, up, down, -Fin.val_eq_zero_iff]
  all_goals split_ifs <;> simp [bit, mark, -Fin.val_eq_zero_iff]
  all_goals split_ifs <;> omega

theorem chosenSize (r : ℕ) : (chosen r).card = 5*(3*r+1)+r+2 := by
  have row (i : ℕ) (hi : i ∈ range r) :
      triple (fun j => bit (chosen r) (c j S)) i = 1 := by
    have hi' := mem_range.mp hi
    have h1 : 3*i+1 < 3*r+1 := by omega
    have h2 : 3*i+2 < 3*r+1 := by omega
    have h3 : 3*i+3 < 3*r+1 := by omega
    simp only [triple, atNat, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3,
      c, bit, mem_chosen, mark]
    split_ifs <;> omega
  rw [split_card, groups, Finset.sum_congr rfl row]
  simp [bit, mark, c, z, I, mass, Nat.mul_comm]
  omega

theorem exactGamma (r : ℕ) (on : Bool) :
    (graph r on).kDominationNumber 2 = 5*(3*r+1)+r+2 := by
  apply Nat.le_antisymm
  · exact ((graph r on).kDominationNumber_le_of_isKDominating (achieves r on)).trans
      (chosenSize r).le
  · let t := {n : ℕ | ∃ D : Finset (V r), (graph r on).IsKDominating 2 D ∧ D.card = n}
    have hn : t.Nonempty := ⟨_, chosen r, achieves r on, rfl⟩
    obtain ⟨D, hD, he⟩ := Nat.sInf_mem hn
    exact (lower hD).trans he.le

end OneEdge
