import LateAt138

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds Stripes.Continue Deep Window.Settling

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

open scoped Classical
variable {v : ℕ}

theorem before_seed (le : m ≤ 6) (pos : 1 ≤ m) (small : symbol k 138 (7+m) ≤ 2) :
    loss (cleared k) 138 (7+m)=0 := by
  have lo : 138 < 2^(7+m) := (by decide : 138 < 2^8).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have no : ¬Seed k 138 (7+m) := mt (seeds138 k _).mp (by omega)
  exact (last_two le_rfl lo (by omega) small no).2.2

theorem given_rule (s : Live b 10 4 3 7 m 1) (le : m ≤ 6)
    (rule : Rule b 10 7 m 1 u v) (parity : b%2=k%2) :
    loss (cleared k) 138 (7+m) =
      if k%2^(widthAt 7 m)=b%2^(widthAt 7 m) ∧ highBits k (widthAt 7 m) ∈ paid u v
      then 2 else 0 := by
  have reach := early_budget (by omega : m ≤ 7)
  by_cases same : k%2^(widthAt 7 m)=b%2^(widthAt 7 m)
  · simp only [and_iff_right same]
    exact rule.cost (s.band reach) same
  have small : symbol k 138 (7+m) ≤ 2 := by
    by_contra! high
    have other := from_ten s.pos high
    exact same (live_equal other s reach (equal_base s other parity).symm)
  rw [before_seed le s.pos small,ite_eq_right (fun h => same h.1)]

/-- One left and one right observation are enough to exclude all
    other survivors on this single parity. -/
theorem moving (s : Live b 10 4 3 7 (m+1) 1) (pos : 1 ≤ m) (le : m ≤ 5)
    (same : l%2^(widthAt 7 m)=b%2^(widthAt 7 m))
    (hit : symbol l (138+2^(7+m)) (7+m+1)=3) (parity : b%2=k%2) :
    loss (cleared k) 138 (7+m)=
      if k%2^(widthAt 7 m)=b%2^(widthAt 7 m) ∧
        highBits k (widthAt 7 m)≠highBits b (widthAt 7 m) ∧
        highBits k (widthAt 7 m)≠highBits l (widthAt 7 m) then 2 else 0 := by
  have reach := early_budget (by omega : m+1 ≤ 7)
  obtain ⟨top,left⟩ := left_alive s pos reach
  obtain ⟨u,v,rule⟩ := (top.band (reach.earlier (Nat.le_succ _))).rule reach
  have first := rule.rule b rfl
  rw [left] at first
  have second := congrArg Prod.snd (rule.rule l same)
  have target : indexAt l 10 7 (m+1) (1+2^m)=3 := by
    rw [indexAt,Deep.plus,← Nat.add_assoc]
    exact hit
  simp only [pairAt,target] at second
  have pair : u%2≠v%2 ∧ u=highBits b (widthAt 7 m) := by
    unfold outcome at first
    split_ifs at first <;> simp at first;omega
  have right : v=highBits l (widthAt 7 m) := by
    unfold outcome at second
    split_ifs at second <;> simp at second;omega
  have bound : highBits k (widthAt 7 m) < 4 := Nat.mod_lt _ (by decide)
  simp only [given_rule top (by omega) rule parity,paid,mem_filter,mem_range,and_iff_right bound,
    outcome,ite_eq_right pair.1,← pair.2,← right]
  split_ifs <;> simp_all

theorem final_step (s : Live b 10 4 3 7 m 1) (le : m ≤ 6)
    (seen : indexAt b 10 7 (m+1) 1=2) (parity : b%2=k%2) :
    loss (cleared k) 138 (7+m)=
      if k%2^(widthAt 7 m)=b%2^(widthAt 7 m) ∧
        highBits k (widthAt 7 m)%2≠highBits b (widthAt 7 m)%2 then 2 else 0 := by
  have reach := early_budget (by omega : m+1 ≤ 7)
  obtain ⟨u,v,rule⟩ := (s.band (reach.earlier (Nat.le_succ _))).rule reach
  have first := congrArg Prod.fst (rule.rule b rfl)
  simp only [pairAt,seen] at first
  have eq : u%2=v%2 ∧ u%2=highBits b (widthAt 7 m)%2 := by
    unfold outcome at first
    split_ifs at first <;> simp at first;omega
  have bound : highBits k (widthAt 7 m) < 4 := Nat.mod_lt _ (by decide)
  have test : highBits k (widthAt 7 m) ∈ paid u v ↔
      highBits k (widthAt 7 m)%2≠highBits b (widthAt 7 m)%2 := by
    rw [paid,mem_filter,mem_range,and_iff_right bound,outcome,ite_eq_left eq.1,eq.2]
    split
    · rename_i h
      exact iff_of_false (by decide) (fun miss => miss h)
    exact iff_of_true rfl (by assumption)
  simp only [given_rule s le rule parity,test]

end Stripes.Reentry
