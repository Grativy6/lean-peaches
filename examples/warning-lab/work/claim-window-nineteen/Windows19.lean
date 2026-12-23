import Blocks19

namespace Window.Nineteen
open Finset Classical
noncomputable section

theorem join (s m n : ℕ) : loss s (m+n)=loss s m+loss (s+m) n := by
  unfold loss tally group
  simp only [card_filter,sum_range_add,Nat.add_assoc]
  congr 1
  apply sum_congr rfl
  intro i _
  split_ifs <;> rfl

theorem loss_le (s n : ℕ) : loss s n≤n :=
  (card_le_card (show group n (fun i => stop (s+i)≠none) ⊆ range n from
    fun _ h => mem_range.mpr (item.mp h).1)).trans_eq (card_range n)

theorem loss_mono {m n : ℕ} (s : ℕ) (h : m≤n) : loss s m≤loss s n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [join]
  exact Nat.le_add_right _ _

theorem window (k s : ℕ) :
    loss s (due k)=79*due k/720 ∨ loss s (due k)=79*due k/720+1 := by
  rw [block]
  have := extra_bound k s
  omega

theorem starting_here {k s : ℕ} (same : s ≡ slot k [MOD due k]) :
    loss s (due k) = 79*due k/720 + if stop s=none then 0 else 1 := by
  rw [block]
  by_cases h : stop s=none
  · have eq : extra k s=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i e
      obtain ⟨l,g,v⟩ := item.mp e
      have r : s+i ≡ s+0 [MOD due k] := by simpa using g.trans same.symm
      have z := (Nat.ModEq.add_left_cancel' _ r).eq_of_lt_of_lt l (due_pos _)
      exact v (by simpa only [z,Nat.add_zero] using h)
    simp [h,eq]
  · have m : 0 ∈ extra k s := item.mpr ⟨due_pos _,by simpa using same,by simpa using h⟩
    have pos := card_pos.mpr (show (extra k s).Nonempty from ⟨0,m⟩)
    have lim := extra_bound k s
    rw [ite_eq_right h]
    omega

theorem attained (k : ℕ) :
    (∃ s, loss s (due k)=79*due k/720) ∧ (∃ s, loss s (due k)=79*due k/720+1) := by
  have a : ∃ s, s ≡ slot k [MOD due k] ∧ stop s=none := by
    cases k with
    | zero => exact ⟨5,by decide,must_pass (n:=5) (by rw [Window.K.saturated _ _ (by decide)])⟩
    | succ d => exact permanent_descendant d
  have b : ∃ s, s ≡ slot k [MOD due k] ∧ stop s≠none := by
    cases k with
    | zero =>
      refine ⟨23,by decide,fun e => ?_⟩
      have h := (second 23).mp ((all_digits _).mp e 2)
      exact (by decide : 23%342≠5) (h.2 (by decide))
    | succ d => exact ((only_corner d _).mpr (Nat.ModEq.refl (corner d))).2
  obtain ⟨x,l,m⟩ := a
  obtain ⟨y,j,e⟩ := b
  exact ⟨⟨x,by rw [starting_here l,ite_eq_left m,add_zero]⟩,
         ⟨y,by rw [starting_here j,ite_eq_right e]⟩⟩

def Budget (s n t : ℕ) :=
  720*loss s n≤79*n+720*t ∧ 79*n≤720*loss s n+720*t

theorem piece (k s : ℕ) : Budget s (due k) 1 := by
  have := window k s
  unfold Budget
  omega

variable {s m n a b : ℕ}

theorem Budget.add (x : Budget s m a) (y : Budget (s+m) n b) : Budget s (m+n) (a+b) := by
  unfold Budget at *
  rw [join]
  omega

theorem Budget.remove (x : Budget s (m+n) a) (y : Budget (s+m) n b) : Budget s m (a+b) := by
  unfold Budget at *
  rw [join] at x
  omega

theorem Budget.more (x : Budget s n a) (h : a≤b) : Budget s n b := by
  unfold Budget at *
  omega

theorem many (k s m : ℕ) : Budget s (m*due k) m := by
  induction m with
  | zero =>
    have := loss_le s 0
    rw [zero_mul]
    unfold Budget
    omega
  | succ m ih => rw [Nat.succ_mul];exact ih.add (piece k _)

end
end Window.Nineteen
