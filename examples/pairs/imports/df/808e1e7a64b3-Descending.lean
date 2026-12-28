import LocalRule
namespace Descending
open Track Edges Orders

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
def change (i j t : Nat) := descending (if t=i then j else if t=j then i else t)

theorem pairs (i j : Nat) (L : 1≤i) (M : i<j) (U : j≤16) :
    valid (change i j) ∧ (accepts (change i j) 512 ↔ i≠15) ∧
    (i=15 → price (change i j)=514) := by
  have tab : ∀ a b : Fin 17, 1 ≤ a.val → a.val < b.val →
      (∀ x y : Fin 17, x.val<y.val → tag (change a.val b.val) x.val ≠ tag (change a.val b.val) y.val) ∧
      (price (change a.val b.val) ≤ 512 ↔ a.val≠15) ∧
      (a.val=15 → price (change a.val b.val)=514) := by
    decide +kernel
  obtain ⟨t,h,a⟩ := tab ⟨i,by omega⟩ ⟨j,by omega⟩ L M
  have v : valid (change i j) := checked t
  exact ⟨v,(optimum _ _ (allowed v)).trans h,a⟩

theorem adjacent (i : Nat) (L : 1≤i) (U : i<15) : price (swap descending i)=512 := by
  have h : ∀ j : Fin 15, 1 ≤ j.val → price (swap descending j.val)=512 := by decide +kernel
  exact h ⟨i,U⟩ L

theorem distinct (t : Nat) (T : neighbor t) (N : ¬middle t) :
    ¬same (prototype t) (swap (prototype t) t) := by
  have v := (witness t T N).1
  intro h
  have e := (exchange (prototype t) t T).2.1
  unfold neighbor at T
  exact v t (t+1) (by omega) (by omega) ((h t (by omega)).trans e.symm)

end Descending
