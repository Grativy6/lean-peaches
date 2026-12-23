import LastSplits

namespace Window.Growing
open Window.K Window.Warning Window.Meters

variable {m n b L d W : ℕ}

def testRow (m b L d n : ℕ) :=
  let y := (along n 24).2
  decide (24<n ∧ 2^b<y ∧ y<2^b+2^(b-L) ∧ y%(2^d*m)=2^b%(2^d*m))

def allSplits (m b W : ℕ) (rows : List ℕ) :=
  (List.range (W+1)).all fun i => testRow m b (W-i) i (rows[i]?.getD 0)

theorem testified (work : testRow m b W d n=true) (lo : L≤W) (room : W≤b) :
    Echo 24 (2^d*m) L n b := by
  simp only [testRow,along_exact,decide_eq_true_eq] at work
  obtain ⟨big,gt,paid,agree⟩ := work
  have near : ways n 24-2^b<2^(b-L) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b-W≤b-L)
    omega
  have length := location (by omega : 2^b<ways n 24) near
  refine ⟨big,lo.trans room,gt,length,(inside (lo.trans room) gt).mpr near,agree,?_⟩
  intro fake
  obtain ⟨_,i,e⟩ := (power_iff _ _).mp fake
  rw [e,Nat.log2_two_pow] at length
  exact gt.ne (by rw [e,length])

theorem all_under {rows : List ℕ} (room : W≤b)
    (yes : allSplits m b W rows=true) : Covers 24 m b W := by
  intro L d cost
  have check := List.all_eq_true.mp yes d (List.mem_range.mpr (by omega))
  exact ⟨_,testified check (by omega) (by omega)⟩

theorem exact_budget {m b S L d : ℕ}
    (low : Covers 24 m b S) (next : L+d=S+1)
    (failure : ∀ n, ¬ Echo 24 (2^d*m) L n b) (W : ℕ) :
    Covers 24 m b W ↔ W≤S := by
  refine ⟨?_,fun h => down h low⟩
  intro a
  by_contra! high
  obtain ⟨n,e⟩ := a L d (by omega)
  exact failure n e

end Window.Growing
