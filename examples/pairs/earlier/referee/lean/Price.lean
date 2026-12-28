import Reports
namespace Clerk
open Thumb

theorem pigeon (n a : Nat) (c : Nat → Nat)
    (fit : ∀ i < n, c i < a) (diff : ∀ i j, i < j → j < n → c i ≠ c j) : n ≤ a := by
  have once : ((List.range n).map c).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun _ y lt => diff _ _ lt (List.mem_range.mp y)) List.pairwise_lt_range
  have sub : (List.range n).map c ⊆ List.range a := by
    intro u h
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (fit i (List.mem_range.mp m))
  simpa using once.length_le_of_subset sub

variable {e : Bool} {d w k s m a : Nat}

theorem lower (ok : can e d w k s m a) : price e d w k s m ≤ a := by
  obtain ⟨send,read,good⟩ := ok
  unfold price
  split
  next nonempty =>
    have base : floorAt e d ≤ lo e d w k := Nat.le_max_left _ _
    by_cases active : lo e d w k < hi e d w k s m
    · let c (i : Nat) := send (source w k s m (lo e d w k + i))
      apply pigeon _ _ c
      · intro i il
        have z := realize nonempty (Nat.le_add_right (lo e d w k) i)
          (by omega : lo e d w k + i ≤ hi e d w k s m) (by omega)
        exact (good _ z.1).1
      · intro i j l r
        exact different good nonempty (Nat.le_add_right (lo e d w k) i)
          (by omega : lo e d w k+i < lo e d w k+j) (by omega)
    · have z := prepare nonempty (Nat.le_refl _)
      have := (good _ z.1).1
      omega
  next => omega

theorem price_iff (e : Bool) (d w k s m a : Nat) :
    can e d w k s m a ↔ price e d w k s m ≤ a :=
  ⟨lower,fun h => ⟨_,_,upper h⟩⟩

/-- The earlier one-bit idea extends to covers when the sender can read the vote totals. -/
def knows (k : Nat) (z : Tags) (v : Board) :=
  decide (k < max (votes true v) (votes false v) + spent z)
theorem one_bit {v : Board} {z : Tags} (align : z.length=blanks v)
    (live : ∃ b, truth k z v b) (b : Bool) :
    truth k z v b ↔ knows k z v = false ∨ majority v = b := by
  obtain ⟨u,h⟩ := live
  rw [truth_iff _ align] at h ⊢
  unfold knows majority
  cases b <;> cases u <;> simp at h ⊢ <;> omega

theorem smallest (d w k s m : Nat) (few : d+w < 5) :
    can false d w k s m 2 := by
  rw [price_iff]
  unfold price lo hi signal level floorAt low high
  simp only [Bool.false_eq_true,ite_false]
  split <;> omega
end Clerk
