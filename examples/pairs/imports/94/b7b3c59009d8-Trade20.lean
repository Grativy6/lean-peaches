import Nearest
namespace Twenty
open Window.Address

theorem singletons : first.all (fun i =>
    decide (2^i ∈ six.map (mask 9)))=true := by decide +kernel

theorem every_one (N : Nat) (l : Panel) : good 6 N l ↔ first ⊆ l := by
  constructor
  · intro G i I
    have U := List.all_eq_true.mp singletons i I
    have A : 2^i ∈ six.map (mask 9) := of_decide_eq_true U
    have T := first_test
    rw [challenge,Bool.and_eq_true] at T
    obtain ⟨j,J,_,K⟩ := edges G (by decide : 6≤6) le_rfl T.1 _ A
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at K
    exact K.symm ▸ J
  exact fun H => more H (all_seven 6 N (by decide))

def room (d N W b : Nat) := ∃ l : Panel, within l W ∧ l.length≤b ∧ good d N l
def price_ok (d W b : Nat) :=
  7≤W ∧ (7≤b ∨ (7≤d ∧ 6≤b) ∨ (17≤d ∧ 15≤W ∧ 5≤b))

theorem reach7 {d N W l} (D : 6≤d) (G : good d N l) (B : within l W) : 7≤W := by
  by_contra! H
  have T : Decides 10 27 d 6 8 N := by
    intro x y X Y U V E
    apply clip _ (le_max_left 8 (d-1))
    apply G x y X Y U V
    intro i I
    have L : i<6 := by have := B _ I;omega
    rw [digit x L,digit y L,E]
  have F := (stairs20 D 6 8 N).mp T
  change 8≤0 at F
  omega

theorem boundary (d N W b : Nat) (D : 6≤d) : room d N W b ↔ price_ok d W b := by
  constructor
  · rintro ⟨l,A,B,G⟩
    have R := reach7 D G A
    refine ⟨R,?_⟩
    have M := (exact_cost d N b D).mp ⟨_,B,G⟩
    unfold price at M
    by_cases K : b≥6
    · split_ifs at M <;> omega
    have V : 17≤d := by split_ifs at M <;> omega
    have E : 15≤W := by
      by_contra! H
      have L : within l 15 := fun i I => by have := A i I; omega
      have U := (nearest5 d N l V L (by omega)).mp G
      have := A 14 (U (by decide))
      omega
    split_ifs at M <;> omega
  · rintro ⟨L,C|⟨V,C⟩|⟨V,T,C⟩⟩
    · exact ⟨first,fun _ I => Nat.lt_of_lt_of_le (List.mem_range.mp I) L,C,all_seven _ _ D⟩
    · refine ⟨middle,?_,C,all_six _ _ V⟩
      intro i I
      simp [middle] at I
      omega
    · refine ⟨five,?_,C,all_five _ _ V⟩
      intro i I
      simp [five] at I
      omega

end Twenty
