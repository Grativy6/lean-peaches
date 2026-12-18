import TwoStories
import Tags

/-!
# The exact cost of the missing question

All prices count appended, individually vulnerable binary positions.
The eight measurement slots keep their original meaning and values.
-/

noncomputable section
open GeometricParity (edges Table)
open EightReadings (Near Packet)
namespace WhichQuestion
variable {n : ℕ}

theorem geometry_needs_one (z : Fin 4 → ℤ) (h : Enough z n geometry) : 1 ≤ n := by
  obtain ⟨write,read,good⟩ := h
  by_contra! small
  let a := write false (edges left) (original z false left)
  let b := write true (edges right) (original z true right)
  have eq : a = b := by
    funext i
    have hi := i.isLt
    omega
  have p : read a received = edges left :=
    good false left received a (.inl ⟨rfl,porch_possible z⟩)
  have q : read a received = edges right :=
    good true right received a (.inl ⟨eq,dust_possible z⟩)
  exact different_tables (left_table.symm.trans (p.symm.trans (q.trans right_table)))

theorem numbers_need_two (z : Fin 4 → ℤ) (h : Enough z n numbers) : 2 ≤ n := by
  obtain ⟨write,read,good⟩ := h
  by_contra! small
  let a := write false (edges left) (original z false left)
  let b := write true (edges left) (original z true left)
  have flip : OneFlip a b := by
    intro i j _ _
    exact Fin.ext (by omega)
  let v := original z true left
  have p : read a v = original z false left :=
    good false left v a (.inl ⟨rfl,cross_near z true false left⟩)
  have q : read a v = original z true left :=
    good true left v a (.inr ⟨rfl,flip⟩)
  exact different_last z (p.symm.trans q)

/-- The same geometric table and the same undamaged numbers can carry
different questions. Fewer than three vulnerable tag bits cannot name them. -/
theorem source_needs_three (z : Fin 4 → ℤ) (h : Enough z n source) : 3 ≤ n := by
  obtain ⟨write,read,good⟩ := h
  by_contra! small
  let a := write false (edges tie) (original z false tie)
  let b := write true (edges tie) (original z true tie)
  obtain ⟨t,ha,hb⟩ := overlap (show n ≤ 2 by omega) a b
  let v := original z false tie
  have p : read t v = false := good false tie v t (.inr ⟨rfl,ha⟩)
  have q : read t v = true := good true tie v t (.inr ⟨identical_clean z,hb⟩)
  exact Bool.false_ne_true (p.symm.trans q)

noncomputable def full : Bool → Table → Packet → Bool × Table × Packet := fun b table u => (b,table,u)

theorem full_needs_three (z : Fin 4 → ℤ) (h : Enough z n full) : 3 ≤ n := by
  obtain ⟨write,read,good⟩ := h
  apply source_needs_three z
  refine ⟨write, fun t v => (read t v).1, ?_⟩
  intro E _ _ b p v t h
  exact congrArg Prod.fst (good b p v t h)

theorem prices (z : Fin 4 → ℤ) :
    IsLeast {m | Enough z m geometry} 1 ∧
    IsLeast {m | Enough z m numbers} 2 ∧
    IsLeast {m | Enough z m source} 3 ∧
    IsLeast {m | Enough z m full} 3 :=
  ⟨⟨geometry_one z, fun _ => geometry_needs_one z⟩,
   ⟨numbers_two z, fun _ => numbers_need_two z⟩,
   ⟨everything_three z source, fun _ => source_needs_three z⟩,
   ⟨everything_three z full, fun _ => full_needs_three z⟩⟩

end WhichQuestion
